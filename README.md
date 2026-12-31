# Sharp Universal Ceiling of Liu's Conditionally i.i.d. Framework for Frankl's Union-Closed Sets Conjecture

> **Rolu Labs Research** · Formal Mathematics Catalog: [rolulabs.xyz/research/formal-math](https://rolulabs.xyz/research/formal-math)

This repository contains the **zero-`sorry` Lean 4 formalization** (`leanprover/lean4:v4.36.0` + Mathlib `v4.36.0`) and **arXiv manuscript** proving the **Sharp Universal Ceiling Theorem** for Liu's conditionally i.i.d. one-coordinate framework (`Proposition 3` in Liu 2025; Costa & Sadhu `arXiv:2610.02295`, Oct 2026).

## Main Result

Let $\Pi^{(0)}$ denote the independent protocol and let $\{\Pi^{(j)}\}$ be **any** finite or infinite family of arbitrary conditionally i.i.d. protocols (with **no** rank-1 separable lower bound $\psi_j(x)\psi_j(y) \le H(\Pi^{(j)}_{1-x,1-y}(0,0))$, **no** continuity assumption, and **no** bilinearized $m(P)/m$ surrogate). Suppose weights $w_0 \ge 0$, $w_j \ge 0$ ($w_0 + \sum_j w_j = 1$) and constant $\gamma > 1$ satisfy Liu's exact Proposition 3 inequality over the coupling class $\mathcal{C}_3(P) = \overline{\operatorname{conv}}\{Q^{\otimes 2}\}$ for every probability measure $P$ on $[0,1]$ with $m(P) \ge m$:
$$w_0 \iint H(xy)\,P(dx)P(dy) + \sum_{j} w_j \inf_{\rho \in \mathcal{C}_3(P)} \iint H\bigl(\Pi^{(j)}_{1-x,1-y}(0,0)\bigr)\,\rho(dx,dy) \;\ge\; \gamma \int H(x)\,P(dx).$$
Then unconditionally:
$$m \;>\; \widehat{m} \;:=\; \frac{1}{2} + \frac{\max_{x \in [0,1]}\bigl(x H(x) - \frac{1}{2}H(x^2)\bigr)}{\log 2} \;=\; 0.617114740033202\ldots$$
and hence every lower bound $c = 1 - m$ attainable by Liu's conditionally i.i.d. framework satisfies
$$c \;<\; \widehat{c} \;:=\; 1 - \widehat{m} \;=\; \mathbf{0.382885259966798\ldots} \;<\; 0.38288526.$$

This strictly tightens **Proposition 7.2** of Costa & Sadhu (`arXiv:2610.02295`) from $0.40036117239\ldots$ all the way to the exact sharp ceiling $\widehat{c}$ (within $5.1 \times 10^{-9}$ of their achieved threshold $0.3828852549667978$), while eliminating both the rank-1 assumption and the bilinearization hypothesis of Theorem 7.1.

## Contents

- `LiuCeiling/Basic.lean`: Core definitions (`binEnt`, `BernoulliCoupling`, `Protocol`, `DiscProb`, `C3Coupling`, `SatisfiesLiuCriterion`, `SatisfiesLiuCriterionInfinite`) and the 10-line 3-point + 2-point proof for both finite and arbitrary infinite protocol mixtures.
- `LiuCeiling/Numeric.lean`: Rigorous rational Taylor certification at $x_0 = 69091/100000$ proving $1 - m < 38288526 / 100000000 = 0.38288526$ using only standard Lean axioms.
- `CheckAxioms.lean`: Automated axiom audit verifying all 8 headline theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- `paper/liu_universal_ceiling.tex`: Publication-ready arXiv LaTeX manuscript.
