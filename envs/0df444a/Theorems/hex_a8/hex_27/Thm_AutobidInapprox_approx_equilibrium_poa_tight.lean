-- Prove2me | Theorems.hex_a8.hex_27.Thm_AutobidInapprox_approx_equilibrium_poa_tight
-- name    : AutobidInapprox.approx_equilibrium_poa_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:42:17.836526+00:00
-- url     : https://prove2.me/theorems/a827c827-d17c-5c1d-830c-644b61258956
-- title:
--   Tightness of the $\frac{2-\beta}{1-\beta}$ price of anarchy for $\beta$-approximate equilibria
-- statement:
--   The bound $(1-\beta)\,\mathrm{LWel}(\boldsymbol y)\le(2-\beta)\,\mathrm{LWel}(\boldsymbol x)$ for $\beta$-approximate equilibria (Definition 2.5) is tight. This extends the tightness of the PoA bound $2$ of Proposition 2.6.
--
--   Let $0\le\beta<1$ and $\varepsilon>0$, and put $V=\frac{1+\varepsilon}{1-\beta}$. Consider the plain instance with two autobidders and two items, values
--   $$v=\begin{pmatrix}1&\varepsilon\\0&V\end{pmatrix},\qquad M=\frac{1+\varepsilon}{\varepsilon}.$$
--   The multipliers $\boldsymbol m=(M,1)$ with autobidder $1$ winning both items form a $\beta$-approximate autobidding equilibrium $\boldsymbol x$. Its welfare is
--   $$\mathrm{LWel}(\boldsymbol x)=1+\varepsilon,$$
--   while the allocation $\boldsymbol y$ giving each item to its highest-value autobidder has
--   $$\mathrm{LWel}(\boldsymbol y)=1+\frac{1+\varepsilon}{1-\beta}.$$
--
--   The ratio $\mathrm{LWel}(\boldsymbol y)/\mathrm{LWel}(\boldsymbol x)$ tends to $\frac{2-\beta}{1-\beta}$ as $\varepsilon\to0$. Hence the PoA of $\beta$-approximate equilibria is exactly $\frac{2-\beta}{1-\beta}$. For $\beta=0$ this is the classical example showing that the factor $2$ cannot be improved.
--
--   The equilibrium works as follows. Autobidder $1$ pays the second price $V$ for item $2$, which it values at $\varepsilon$. Its total value $1+\varepsilon$ meets the approximate RoS constraint $\sum_jx_{1j}v_{1j}\ge(1-\beta)\sum_jx_{1j}p_{1j}$ with equality.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Proposition 2.6 (p. 9, proof in A.1) and Definition 2.5 (p. 9); companion to AutobidInapprox.approx_equilibrium_poa

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **The approximate price-of-anarchy bound `(2 − β)/(1 − β)` is tight** (Proposition 2.6 and
Definition 2.5 of arXiv:2602.09110v1). For `β ∈ [0, 1)` and `ε > 0` there is a plain instance with
two autobidders and two items, having a `β`-approximate autobidding equilibrium `x` of welfare
`1 + ε` and an allocation `y` of welfare `1 + (1 + ε)/(1 − β)`; the ratio tends to
`(2 − β)/(1 − β)` as `ε → 0`. -/
theorem approx_equilibrium_poa_tight (β ε : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 < ε) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x y : Fin 2 → Fin 2 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧ IsAllocation y ∧
      I.welfare x = 1 + ε ∧ I.welfare y = 1 + (1 + ε) / (1 - β) := by sorry

end AutobidInapprox
