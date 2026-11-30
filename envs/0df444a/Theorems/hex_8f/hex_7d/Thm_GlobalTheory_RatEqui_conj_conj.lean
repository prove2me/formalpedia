-- Prove2me | Theorems.hex_8f.hex_7d.Thm_GlobalTheory_RatEqui_conj_conj
-- name    : GlobalTheory.RatEqui.conj_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:05:49.584122+00:00
-- url     : https://prove2.me/theorems/8f7d0949-2ba3-5adb-9bf8-2611a01aa6ea
-- title:
--   Rat Equi: conj conj
-- statement:
--   The Rat Equi construction uses the conj conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddEqOfEven.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddEqOfEven.lean#L21-L24

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_30.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuumStatement
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuumStatement
import Definitions.hex_45.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneScalarAvoidingMatrixEigenvaluesStatement
import Definitions.hex_1d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorVacuumExactConstantEvenRankStatement
import Definitions.hex_d4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackFirstGroupRationalPointEqSmulStatement
import Definitions.hex_44.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackSecondGroupRationalPointEqDetSmulStatement
import Definitions.hex_9e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddEqOfEven
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_20.hex_36.Thm_GlobalTheory_RatEqui_Col_conj_conj
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_RatRow_conj_conj
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.RatEqui

theorem GlobalTheory.RatEqui.conj_conj (D : D7) (x : D.host.E) : D.host.conj (D.host.conj x) = x := by sorry
