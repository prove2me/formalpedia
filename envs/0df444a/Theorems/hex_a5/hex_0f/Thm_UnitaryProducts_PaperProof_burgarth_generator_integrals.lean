-- Prove2me | Theorems.hex_a5.hex_0f.Thm_UnitaryProducts_PaperProof_burgarth_generator_integrals
-- name    : UnitaryProducts.PaperProof.burgarth_generator_integrals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:25:11.686629+00:00
-- url     : https://prove2.me/theorems/a50f2890-022f-5d87-93ac-9d8fd08bba87
-- title:
--   Paper Proof: burgarth generator integrals
-- statement:
--   Both integrals of the generator norms have at most linear runtime growth.
--   The unrounded one is exactly `T` times its normalized integral.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L202-L227
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L202-L227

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

theorem UnitaryProducts.PaperProof.burgarth_generator_integrals {H : ℝ → 𝕄}
    (hc : ContinuousOn H (Icc (0 : ℝ) 1)) {T : ℕ} (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, ‖H (t / T)‖) = (T : ℝ) * ∫ s in (0 : ℝ)..1, ‖H s‖ ∧
    (∫ t in (0 : ℝ)..T, ‖H (t / T)‖) ≤ (T : ℝ) * unitSupNorm H ∧
    (∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) ≤ (T : ℝ) * unitSupNorm H := by sorry
