-- Prove2me | Theorems.hex_ca.hex_ff.Thm_GlobalTheory_ArcBaseChange_srel_of_rig
-- name    : GlobalTheory.ArcBaseChange.srel_of_rig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:35:41.752548+00:00
-- url     : https://prove2.me/theorems/caff1b9d-7b93-558f-bf96-30d421a80e82
-- title:
--   Arc Base Change: srel of rig
-- statement:
--   The Arc Base Change construction uses the srel of rig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TangentVectorsThetaSectionArcWitnessBaseChange.lean#L118-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TangentVectorsThetaSectionArcWitnessBaseChange.lean#L118-L134

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformiza
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChange
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcBaseChange
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}

theorem GlobalTheory.ArcBaseChange.srel_of_rig {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G']
    [IsCommMonObj G'] (hs : Function.Surjective G'.hom.appTop.hom) {L₁ L₂ : RigLB G} {L₁' L₂' : RigLB G'}
    (hL : L₁ = L₂) (hL' : L₁' = L₂') {Ψ₁ Ψ₂ : G'.left ⟶ G.left} (hΨ : Ψ₂ = Ψ₁) {e₁ e₂} (he : e₂ = e₁)
    {h₁ : eSec G' ≫ Ψ₁ = e₁ ≫ eSec G} {h₂ : eSec G' ≫ Ψ₂ = e₂ ≫ eSec G}
    {w₁ : LB.Iso L₁'.L (L₁.L.pull Ψ₁)} {w₂ : LB.Iso L₂'.L (L₂.L.pull Ψ₂)} (g₁ : w₁.IsGen) (g₂ : w₂.IsGen)
    (m₁ : LB.Gen.Maps (LB.linCombIso w₁ (K := PUnit) (fun _ => eSec G') (fun _ => 1)) L₁'.rig
      (rigPullOf Ψ₁ e₁ h₁ L₁.L L₁.rig))
    (m₂ : LB.Gen.Maps (LB.linCombIso w₂ (K := PUnit) (fun _ => eSec G') (fun _ => 1)) L₂'.rig
      (rigPullOf Ψ₂ e₂ h₂ L₂.L L₂.rig))
    {θ₁ : L₁.L.Sec} {θ₂ : L₂.L.Sec} (hθ : HEq θ₂ θ₁) {θ₂' : L₂'.L.Sec} (H : SRel w₂ θ₂ θ₂') :
    ∃ θ₁' : L₁'.L.Sec, HEq θ₂' θ₁' ∧ SRel w₁ θ₁ θ₁' := by sorry
