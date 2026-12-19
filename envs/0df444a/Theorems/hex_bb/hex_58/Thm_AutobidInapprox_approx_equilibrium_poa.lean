-- Prove2me | Theorems.hex_bb.hex_58.Thm_AutobidInapprox_approx_equilibrium_poa
-- name    : AutobidInapprox.approx_equilibrium_poa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:36:27.180485+00:00
-- url     : https://prove2.me/theorems/bb5809ab-d90a-5ae7-b27e-4090918042bd
-- title:
--   Price of anarchy of $\beta$-approximate equilibria: $(1-\beta)\,\mathrm{LWel}(y)\le(2-\beta)\,\mathrm{LWel}(x)$
-- statement:
--   This is the price-of-anarchy bound of Proposition 2.6 (Aggarwal et al., 2019) extended to the $\beta$-approximate autobidding equilibria of Definition 2.5. The proof follows the argument of Section A.1.
--
--   Let $I$ be a valid autobidding instance (values $v_{ij}\ge0$, $M\ge1$), let $\beta\le1$, and let $(\boldsymbol m,\boldsymbol x)$ be a $\beta$-approximate autobidding equilibrium of $I$. Then every allocation $\boldsymbol y$ (with $y_{ij}\in[0,1]$ and $\sum_i y_{ij}=1$) satisfies
--   $$(1-\beta)\,\mathrm{LWel}(\boldsymbol y)\ \le\ (2-\beta)\,\mathrm{LWel}(\boldsymbol x).$$
--
--   For $\beta<1$ this reads $\mathrm{LWel}(\boldsymbol y)\le\frac{2-\beta}{1-\beta}\,\mathrm{LWel}(\boldsymbol x)$, so the price of anarchy of $\beta$-approximate equilibria is at most $\frac{2-\beta}{1-\beta}=2+O(\beta)$. For $\beta=0$ it recovers the factor $2$ of Proposition 2.6. Liquid welfare equals ordinary welfare here, since budgets are infinite and RoS targets equal $1$.
--
--   This quantifies the remark (Remark 2.7) that the analysis carries over to approximate equilibria. In particular, the trivial approximation guaranteed by any equilibrium degrades gracefully with $\beta$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Proposition 2.6 and its proof in Section A.1 (p. 26), applied to Definition 2.5 (p. 9); cf. Remark 2.7

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Price of anarchy of approximate equilibria** (the argument of Proposition 2.6, Section A.1 of
arXiv:2602.09110v1, applied to Definition 2.5). If `(m, x)` is a `β`-approximate autobidding
equilibrium with `β ≤ 1` on a valid instance, then every allocation `y` satisfies
`(1 − β) · Wel(y) ≤ (2 − β) · Wel(x)`; for `β = 0` this is the bound `Wel(y) ≤ 2 Wel(x)`. -/
theorem approx_equilibrium_poa {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (β : ℝ) (hβ1 : β ≤ 1) (m : N → ℝ) (x y : N → S → ℝ)
    (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) :
    (1 - β) * I.welfare y ≤ (2 - β) * I.welfare x := by sorry

end AutobidInapprox
