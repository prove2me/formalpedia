-- Prove2me | Theorems.hex_9f.hex_37.Thm_GlobalTheory_RawLift_rawLift_main
-- name    : GlobalTheory.RawLift.rawLift_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:03:07.259819+00:00
-- url     : https://prove2.me/theorems/9f376032-46a2-50a3-8cb3-7319213917e3
-- title:
--   Raw Lift: raw Lift main
-- statement:
--   The Raw Lift construction uses the raw Lift main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InnerPosOfInnerNe.lean#L47-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InnerPosOfInnerNe.lean#L47-L69

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCartanInvOneOfOnb
import Definitions.hex_1f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardLiftAdjointEqUpwardThetaIntegralStatement
import Definitions.hex_55.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffSpaceLevelFixesFockVectors
import Definitions.hex_fd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockVacOmFin
import Definitions.hex_be.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealLow
import Definitions.hex_56.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivAtOne
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCoeffVanishesOffLevelBadPlacesStatement
import Definitions.hex_b1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIPEqStarL2
import Definitions.hex_af.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSumOfRank
import Definitions.hex_a6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnderEqOfConj
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
import Definitions.hex_5e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormIntegralStarMulSqLe
import Definitions.hex_28.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisVec
import Definitions.hex_e6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfInnerEq
import Definitions.hex_42.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InnerNeSpherical
import Definitions.hex_3a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsFinIdem
import Definitions.hex_9b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RawLiftOntoOfUpInj
import Definitions.hex_f4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatSpanOfLaws
import Definitions.hex_a0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdjointInjectiveSurjectiveAndPositiveScalar
import Definitions.hex_94.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InnerPosOfInnerNe
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory GlobalTheory.RawLift

theorem GlobalTheory.RawLift.rawLift_main : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type)
    (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
    (R : RealDat D A Ks) (F : Face D A), Laws R F → R.FullP → RallisConv D →
    ThOnto R ∧ ∀ i t, UpInj R i t ∧ InnerPos R i t ∅ ∧ PartsSpan R i ∅ := by sorry
