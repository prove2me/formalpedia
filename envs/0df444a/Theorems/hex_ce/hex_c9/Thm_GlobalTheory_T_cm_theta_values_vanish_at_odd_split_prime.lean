-- Prove2me | Theorems.hex_ce.hex_c9.Thm_GlobalTheory_T_cm_theta_values_vanish_at_odd_split_prime
-- name    : GlobalTheory.T.cm_theta_values_vanish_at_odd_split_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:55:23.322045+00:00
-- url     : https://prove2.me/theorems/cec93fd0-5966-529e-96d3-74ed713f04ff
-- title:
--   T: cm theta values vanish at odd split prime
-- statement:
--   The T construction uses the cm theta values vanish at odd split prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaValuesVanishAtOddSplitPrimeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaValuesVanishAtOddSplitPrimeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_dd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaValuesVanishAtOddSplitPrime
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_d4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaValuesVanishAtOddSplitPrimeStatement
import Theorems.hex_7e.hex_68.Thm_GlobalTheory_ThetaSplit_splitZero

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_theta_values_vanish_at_odd_split_prime : ∀ D : D7, GL3Theta.splitZero D := by sorry
