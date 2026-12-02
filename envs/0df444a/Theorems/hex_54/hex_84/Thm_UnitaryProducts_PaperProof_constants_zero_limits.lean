-- Prove2me | Theorems.hex_54.hex_84.Thm_UnitaryProducts_PaperProof_constants_zero_limits
-- name    : UnitaryProducts.PaperProof.constants_zero_limits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:32:50.767028+00:00
-- url     : https://prove2.me/theorems/54841597-9834-5334-8b70-971165268cb9
-- title:
--   Paper Proof: constants zero limits
-- statement:
--   Appendix B: the assigned values of `c₀` and `κ` at width zero are
--   limits of their closed formulas. The first follows from the analytic frame
--   multiplier, and the second from continuity of the sinc function.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L224-L257
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L224-L257

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.constants_zero_limits :
    Tendsto cellConstant (𝓝 (0 : ℝ)) (𝓝 (1 / 24)) ∧
    Tendsto (fun w : ℝ ↦ if w = 0 then 1 else (w / 2) / Real.sin (w / 2))
      (𝓝 0) (𝓝 1) := by sorry
