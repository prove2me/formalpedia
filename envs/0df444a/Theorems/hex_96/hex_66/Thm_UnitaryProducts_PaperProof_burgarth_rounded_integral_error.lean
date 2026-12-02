-- Prove2me | Theorems.hex_96.hex_66.Thm_UnitaryProducts_PaperProof_burgarth_rounded_integral_error
-- name    : UnitaryProducts.PaperProof.burgarth_rounded_integral_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:15.911183+00:00
-- url     : https://prove2.me/theorems/96660a87-50c1-59e5-bcea-4417c99acfd4
-- title:
--   Paper Proof: burgarth rounded integral error
-- statement:
--   The rounded generator-norm integral differs from the continuous one by
--   at most a runtime-independent constant. Thus both have the same linear term.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L231-L254
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L231-L254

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

theorem UnitaryProducts.PaperProof.burgarth_rounded_integral_error {H Hd : ℝ → 𝕄} {D : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D) {T : ℕ} (hT : 0 < T) :
    |(∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) -
      (T : ℝ) * ∫ s in (0 : ℝ)..1, ‖H s‖| ≤ D / 2 := by sorry
