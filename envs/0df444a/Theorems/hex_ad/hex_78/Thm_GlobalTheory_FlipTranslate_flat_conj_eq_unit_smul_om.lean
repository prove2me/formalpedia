-- Prove2me | Theorems.hex_ad.hex_78.Thm_GlobalTheory_FlipTranslate_flat_conj_eq_unit_smul_om
-- name    : GlobalTheory.FlipTranslate.flat_conj_eq_unit_smul_om
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:14:49.290485+00:00
-- url     : https://prove2.me/theorems/ad780786-b592-5648-85e7-ce0d05cd9d8e
-- title:
--   Flip Translate: flat conj eq unit smul om
-- statement:
--   The Flip Translate construction uses the flat conj eq unit smul om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumLiftDatumSameHalfTranslateConjugatePlac.lean#L746-L804
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumLiftDatumSameHalfTranslateConjugatePlac.lean#L746-L804

import Mathlib
import Definitions.hex_53.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFrMulInv
import Definitions.hex_14.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatVectorThreeStepsConjugatePlaces
import Definitions.hex_37.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatVectorEqUnitSmulCentralTranslatePlacePart
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffFrameMatrixIntegralOnH
import Definitions.hex_18.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffAdjointFrameMatrixInte
import Definitions.hex_a6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeIffUniformiserReductionVanishes
import Definitions.hex_2a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarDilationElementSupportDetPullback
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_64.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisOFixOfIsThetaAt
import Definitions.hex_de.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceAt
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Definitions.hex_4d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumLiftDatumSameHalfTranslateConjugatePlac
import Theorems.hex_43.hex_df.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_int_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ff.hex_23.Thm_Formalism_FourierDecayAlt_P_S3x8_int_mul
import Theorems.hex_4f.hex_93.Thm_Formalism_FourierDecayAlt_P_TwoBlockPoint_int_mul
import Theorems.hex_a6.hex_83.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_int_mul
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_8a.hex_35.Thm_GlobalTheory_DilScalar_int_mul
import Theorems.hex_65.hex_a2.Thm_GlobalTheory_ExportSeries_Model_ct_mul
import Theorems.hex_67.hex_c3.Thm_GlobalTheory_ExportSeries_Model_int_ct
import Theorems.hex_e2.hex_d6.Thm_GlobalTheory_ExportSeries_Model_int_mul
import Theorems.hex_66.hex_db.Thm_GlobalTheory_FrameRed_int_mul
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_ac.hex_e9.Thm_GlobalTheory_PrincipalCompletion_fg
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.ExportSeries
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.ConjTwist (BaseOf UnitOff)
open GlobalTheory.FlatVecSum (princ)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
open GlobalTheory.BigOn.Exp.TupLe.Swap
open GlobalTheory GlobalTheory.FlipTranslate
open GlobalTheory.BaseCmp GlobalTheory.OnCmp Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas GlobalTheory.PartFlat
open GlobalTheory.ExportSeries.Model (ct int_mul int_ct ct_mul)

theorem GlobalTheory.FlipTranslate.flat_conj_eq_unit_smul_om : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → QGuard R → ∀ (i : Fin D.R.m) (t : T0), VStd D i → ∀ (B : Base (Vc D i) (Wc D i)) (ψ : Twist D Circle), B.Good → BaseOf R i B → ψ.Good → B.admitted ψ.Q → R.xi t = B.de.chi * ψ.chi → idem (R.Q t) + cA D (idem (R.Q t)) = idem (B.de.Q ∪ ψ.Q) + cA D (idem (B.de.Q ∪ ψ.Q)) → ∀ (eg ea et : AE D) (fg b : WO (Vc D i) (Wc D i) → ℂ), IsIdemSum eg R.Pg → IsIdemSum ea (keepPart (R := R) t (B.de.Q ∪ ψ.Q)) → IsIdemSum et (flipPart (R := R) t (B.de.Q ∪ ψ.Q)) → GlobalTheory.BaseCmp.IsTypeVec R i eg fg → ThAt R i ea fg (GlobalTheory.BaseCmp.flatDat R i (keepPart (R := R) t (B.de.Q ∪ ψ.Q)) (R.xiR t) ea) b → ∃ (z : GA D (Vc D i)) (c : ℂ), SuppAt et (Vc D i) z ∧ SuppAt (idem (R.Q t)) (Vc D i) z ∧ UnitOff (GlobalTheory.TwistField.tupPrime R t) c ∧ ∀ f₁ f₂, ThAt R i (cA D et) b (GlobalTheory.BaseCmp.flatDat R i ((flipPart (R := R) t (B.de.Q ∪ ψ.Q)).image conjPl) (fun PP => B.de.locC PP * ψ.locC PP) (cA D et)) f₁ → ThAt R i (cA D et) b (adjDat R i (flipPart (R := R) t (B.de.Q ∪ ψ.Q)) (R.xiR t) (cA D et)) f₂ → f₁ = c • R.ωP i t (z⁻¹, 1) f₂ := by sorry
