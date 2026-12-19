-- Prove2me | Theorems.hex_82.hex_11.Thm_AutobidInapprox_approx_poa_value_ratio_strong_tight
-- name    : AutobidInapprox.approx_poa_value_ratio_strong_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:28:35.253418+00:00
-- url     : https://prove2.me/theorems/82111ca6-992e-5e1b-ba7b-0f97312e2a50
-- title:
--   The sharper approximate value-ratio PoA bound $(1-\beta)\rho\,\mathrm{OPT}\le((2-\beta)\rho-1)\mathrm{Wel}$ is attained
-- statement:
--   This result shows that the sharper price-of-anarchy bound for approximate equilibria with value ratio $\rho$,
--
--   $$
--   (1-\beta)\,\rho\,\mathrm{OPT}\le\bigl((2-\beta)\rho-1\bigr)\,\mathrm{Wel}(x),
--   $$
--
--   is attained.
--
--   **Claim.** Let $\beta\in[0,1)$, let $\rho$ satisfy $(1-\beta)\rho\ge1$, and let the cap satisfy $M\ge(1-\beta)\rho$. There is a valid instance without reserve prices, with two autobidders and two items, whose positive values on each item are within a factor $\rho$ of each other. On it there is a $\beta$-approximate autobidding equilibrium $x$ with $\mathrm{Wel}(x)>0$ and
--
--   $$
--   (1-\beta)\rho\,\mathrm{OPT}=\bigl((2-\beta)\rho-1\bigr)\mathrm{Wel}(x).
--   $$
--
--   So in this range of parameters the ratio $\frac{2-\beta}{1-\beta}-\frac1{(1-\beta)\rho}$ is the exact worst case.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The sharper approximate value-ratio price-of-anarchy bound is attained** (Definition 2.5,
p. 9, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every `β ∈ [0, 1)`, every value ratio `ρ` with `(1 - β) ρ ≥ 1` and every
cap `M ≥ (1 - β) ρ` there is a valid no-reserve instance with two autobidders and two items whose
positive values on each item are within a factor `ρ` of each other, and a `β`-approximate
autobidding equilibrium `x` with `(1 - β) ρ · OPT = ((2 - β) ρ - 1) · Wel(x)` and `Wel(x) > 0`. -/
theorem approx_poa_value_ratio_strong_tight (M ρ β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hρ1 : 1 ≤ (1 - β) * ρ) (hρM : (1 - β) * ρ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧ 0 < I.welfare x ∧
      (1 - β) * ρ * I.optAllocWelfare = ((2 - β) * ρ - 1) * I.welfare x := by
  sorry

end AutobidInapprox
