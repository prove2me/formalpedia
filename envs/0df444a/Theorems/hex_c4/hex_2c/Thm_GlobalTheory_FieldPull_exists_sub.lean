-- Prove2me | Theorems.hex_c4.hex_2c.Thm_GlobalTheory_FieldPull_exists_sub
-- name    : GlobalTheory.FieldPull.exists_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:29.427923+00:00
-- url     : https://prove2.me/theorems/c42cbc08-dc2a-5c5b-b6ea-974602b4ac4d
-- title:
--   Field Pull: exists sub
-- statement:
--   The Field Pull construction uses the exists sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCountableModel.lean#L171-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCountableModel.lean#L171-L247

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_3a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableClosed
import Definitions.hex_bb.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompRel
import Definitions.hex_4b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValuesStatement
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOverSubfieldStatement
import Definitions.hex_d8.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPairDescentAlgClosedSubfieldStatement
import Definitions.hex_4a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesIsoFieldPullbackStatement
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAddInjective
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableModel
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.FieldPull
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull GlobalTheory.TorusExt GlobalTheory.QkPullEquiv
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem GlobalTheory.FieldPull.exists_sub (hL : Laws) (hGt : BrGtSt) (hWp : BrWpSt) {R F F' : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Field F] [IsAlgClosed F] [CharZero F] [Field F'] [IsAlgClosed F'] [Algebra (FractionRing R) F]
    [Algebra (FractionRing R) F'] (f : F →+* F')
    (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F') (A' : ArcF D R F') :
    ∃ A : ArcF D R F, Exact f A A' := by sorry
