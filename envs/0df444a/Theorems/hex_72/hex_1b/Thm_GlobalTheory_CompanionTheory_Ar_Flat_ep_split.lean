-- Prove2me | Theorems.hex_72.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ep_split
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ep_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:46:43.229206+00:00
-- url     : https://prove2.me/theorems/721beaad-b94c-4b88-9440-73436baa40cf
-- title:
--   Flat: ep split
-- statement:
--   The Flat construction uses the ep split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EpSplit.lean#L6-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EpSplit.lean#L6-L23

import Mathlib
import Definitions.hex_89.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EpSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.ep_split : ∀ (p j : ℕ), 2 ≤ p →
    HasSum (fun n : ℕ => (j : ℝ) / (p : ℝ) ^ (n + 1)) ((j : ℝ) / ((p : ℝ) - 1)) := by sorry
