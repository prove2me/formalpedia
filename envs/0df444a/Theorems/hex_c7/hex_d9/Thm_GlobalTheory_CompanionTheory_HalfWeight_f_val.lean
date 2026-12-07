-- Prove2me | Theorems.hex_c7.hex_d9.Thm_GlobalTheory_CompanionTheory_HalfWeight_f_val
-- name    : GlobalTheory.CompanionTheory.HalfWeight.f_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:04.710512+00:00
-- url     : https://prove2.me/theorems/c7d99d1e-0838-5693-b230-2723785f0db7
-- title:
--   Half Weight: f val
-- statement:
--   The Half Weight construction uses the f val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L48-L51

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

theorem GlobalTheory.CompanionTheory.HalfWeight.f_val (f : ℤ → ℂ) (d : ℕ) [NeZero d] (hf : ∀ x, f (x + d) = f x) (x : ℤ) :
    f (((x : ZMod d).val : ℕ) : ℤ) = f x := by sorry
