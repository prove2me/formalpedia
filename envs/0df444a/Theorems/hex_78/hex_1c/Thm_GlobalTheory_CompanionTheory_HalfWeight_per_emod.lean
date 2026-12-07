-- Prove2me | Theorems.hex_78.hex_1c.Thm_GlobalTheory_CompanionTheory_HalfWeight_per_emod
-- name    : GlobalTheory.CompanionTheory.HalfWeight.per_emod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:15.689512+00:00
-- url     : https://prove2.me/theorems/781c05af-1d61-526d-8322-e431c5bb372c
-- title:
--   Half Weight: per emod
-- statement:
--   The Half Weight construction uses the per emod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L39-L46

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_90.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootOfUnityCharacterPeriodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
open Finset

theorem GlobalTheory.CompanionTheory.HalfWeight.per_emod (f : ℤ → ℂ) (d : ℕ) (hf : ∀ x, f (x + d) = f x) (x : ℤ) : f (x % d) = f x := by sorry
