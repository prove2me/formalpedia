-- Prove2me | Theorems.hex_cf.hex_a9.Thm_GlobalTheory_FinWeil_sqrt_pow_nat
-- name    : GlobalTheory.FinWeil.sqrt_pow_nat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:15:32.474462+00:00
-- url     : https://prove2.me/theorems/cfa9e0c0-3505-52df-83a4-05f193e2f866
-- title:
--   Fin Weil: sqrt pow nat
-- statement:
--   The Fin Weil construction uses the sqrt pow nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGoodIndexNormalizationNegativeInert.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGoodIndexNormalizationNegativeInert.lean#L28-L32

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_8c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCmIdempotentsSelectConjugatePrimes
import Definitions.hex_fa.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGoodIndexNormalizationNegativeInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.FinWeil

theorem GlobalTheory.FinWeil.sqrt_pow_nat (q f : ℕ) : ((Real.sqrt q : ℝ) : ℂ) ^ f = (Real.sqrt ((q ^ f : ℕ) : ℝ) : ℂ) := by sorry
