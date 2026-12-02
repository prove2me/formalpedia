-- Prove2me | Theorems.hex_c7.hex_8d.Thm_UnitaryProducts_PaperProof_burgarth_rounded_integral_linear_limit
-- name    : UnitaryProducts.PaperProof.burgarth_rounded_integral_linear_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:31:32.367873+00:00
-- url     : https://prove2.me/theorems/c78d499f-26b9-5a9f-8c95-1d308b5b2455
-- title:
--   Paper Proof: burgarth rounded integral linear limit
-- statement:
--   The normalized rounded generator-norm integral tends to the same path
--   integral as the continuous one. This is the precise linear-growth assertion
--   behind the introduction's `O(1)` comparison of bounds.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L259-L281
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L259-L281

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.burgarth_rounded_integral_linear_limit {H Hd : ℝ → 𝕄} {D : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D) :
    Tendsto (fun T : ℕ ↦
      (∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) / T)
      atTop (𝓝 (∫ s in (0 : ℝ)..1, ‖H s‖)) := by sorry
