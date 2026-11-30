-- Prove2me | Theorems.hex_a7.hex_28.Thm_GlobalTheory_CompanionTheory_PrimesInProgressionsRelativeModel_exists_exponent
-- name    : GlobalTheory.CompanionTheory.PrimesInProgressionsRelativeModel.exists_exponent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:02:08.973833+00:00
-- url     : https://prove2.me/theorems/a72872d0-53d4-4d1a-9c49-92d2a5307764
-- title:
--   Primes In Progressions Relative Model: exists exponent
-- statement:
--   The Primes In Progressions Relative Model construction uses the exists exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/PublishedGlobalResults/InvLogIntervalIntegrable.lean#L122-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/PublishedGlobalResults/InvLogIntervalIntegrable.lean#L122-L133

import Mathlib
import Definitions.hex_44.hex_e9.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_PrimesInProgressionsRelative
import Definitions.hex_32.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PrimesInProgressionsRelativeOfTzRat
import Definitions.hex_07.hex_84.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_InvLogIntervalIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimesInProgressionsRelativeModel

theorem GlobalTheory.CompanionTheory.PrimesInProgressionsRelativeModel.exists_exponent {C c : ℝ} (C₀ : ℝ) (hc : 0 < c) :
    ∃ L : ℝ, C₀ ≤ L ∧ 2 ≤ L ∧ C * Real.exp (-(c * L)) + C * Real.exp (-(c * Real.sqrt L)) < 1 := by sorry
