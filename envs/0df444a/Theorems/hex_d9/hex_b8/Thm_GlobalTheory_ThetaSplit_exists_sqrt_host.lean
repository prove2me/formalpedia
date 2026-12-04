-- Prove2me | Theorems.hex_d9.hex_b8.Thm_GlobalTheory_ThetaSplit_exists_sqrt_host
-- name    : GlobalTheory.ThetaSplit.exists_sqrt_host
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:57:10.980675+00:00
-- url     : https://prove2.me/theorems/d9b828ca-3b33-50c9-83bb-888148968f14
-- title:
--   Theta Split: exists sqrt host
-- statement:
--   The Theta Split construction uses the exists sqrt host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaValuesVanishAtOddSplitPrime.lean#L59-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaValuesVanishAtOddSplitPrime.lean#L59-L69

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
import Definitions.hex_dd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaValuesVanishAtOddSplitPrime
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj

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
open GlobalTheory GlobalTheory.ThetaSplit

theorem GlobalTheory.ThetaSplit.exists_sqrt_host (D : D7) : ∃ b : 𝓞 D.host.K, ((b : D.host.K) : D.host.E) ^ 2 = -(D.host.d : D.host.E) ∧
    D.host.conj ((b : D.host.K) : D.host.E) = -((b : D.host.K) : D.host.E) := by sorry
