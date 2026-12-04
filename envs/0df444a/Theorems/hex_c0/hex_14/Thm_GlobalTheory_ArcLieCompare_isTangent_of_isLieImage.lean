-- Prove2me | Theorems.hex_c0.hex_14.Thm_GlobalTheory_ArcLieCompare_isTangent_of_isLieImage
-- name    : GlobalTheory.ArcLieCompare.isTangent_of_isLieImage
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:43:59.877595+00:00
-- url     : https://prove2.me/theorems/c0143ea5-8d86-5517-b7a6-e7da48738534
-- title:
--   Arc Lie Compare: is Tangent of is Lie Image
-- statement:
--   The Arc Lie Compare construction uses the is Tangent of is Lie Image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsTangentOfIsLieImage.lean#L146-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsTangentOfIsLieImage.lean#L146-L202

import Mathlib
import Definitions.hex_93.hex_bd.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieArcSt
import Definitions.hex_cd.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LieLiftsTangentReduction
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTangentOfIsLieImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLieCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.LieLiftsTangentReduction
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {K₁ : Type} [Field K₁] {b : O →+* K₁}
  {a : ArcIn Dw l β K₁ b} {χ : Sp (PowerSeries K₁) ⟶ Y.X}

theorem GlobalTheory.ArcLieCompare.isTangent_of_isLieImage
    (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := K₁)) PowerSeries.X χ)
    {ν : GtPt a.D₀ (epsR K₁)} (hν : IsGtTangent ν) {v : epsR (PowerSeries K₁) ⟶ W.t.G} (hv : IsLieImage W ν v) :
    IsTangent v := by sorry
