-- Prove2me | Theorems.hex_9f.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Small_mertens_first_log_four
-- name    : GlobalTheory.CompanionTheory.Ar.Small.mertens_first_log_four
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:13:58.003957+00:00
-- url     : https://prove2.me/theorems/9f308653-3071-4e04-a01a-44f178657307
-- title:
--   Small: mertens first log four
-- statement:
--   The Small construction uses the mertens first log four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumPrimeLogDivLe.lean#L6-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumPrimeLogDivLe.lean#L6-L58

import Mathlib
import Definitions.hex_82.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PMertensUpper
import Definitions.hex_f0.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumPrimeLogDivLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small

theorem GlobalTheory.CompanionTheory.Ar.Small.mertens_first_log_four :
    ∀ x : ℝ, 1 ≤ x →
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p / p ≤ Real.log x + Real.log 4 := by sorry
