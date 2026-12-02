-- Prove2me | Theorems.hex_c1.hex_d8.Thm_UnitaryProducts_Corrector_hasDerivWithinAt_complex_clm_apply
-- name    : UnitaryProducts.Corrector.hasDerivWithinAt_complex_clm_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:52.946062+00:00
-- url     : https://prove2.me/theorems/c1d8f9d6-42ad-5abc-83a6-639023b2918b
-- title:
--   Corrector: has Deriv Within At complex clm apply
-- statement:
--   Evaluation of a complex-linear operator curve along a real parameter.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedDerivative.lean#L34-L40
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedDerivative.lean#L34-L40

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_b7.hex_df.Def_UnitaryProducts_PaperProof_MatrixSeries
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.Corrector
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem UnitaryProducts.Corrector.hasDerivWithinAt_complex_clm_apply {L : ℝ → E →L[ℂ] F} {Ld : E →L[ℂ] F}
    {v : ℝ → E} {vd : E} {S : Set ℝ} {s : ℝ}
    (hL : HasDerivWithinAt L Ld S s) (hv : HasDerivWithinAt v vd S s) :
    HasDerivWithinAt (fun t ↦ L t (v t)) (Ld (v s) + L s vd) S s := by sorry
