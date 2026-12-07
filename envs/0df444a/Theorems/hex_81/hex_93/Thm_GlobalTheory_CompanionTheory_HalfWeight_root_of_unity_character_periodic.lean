-- Prove2me | Theorems.hex_81.hex_93.Thm_GlobalTheory_CompanionTheory_HalfWeight_root_of_unity_character_periodic
-- name    : GlobalTheory.CompanionTheory.HalfWeight.root_of_unity_character_periodic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:14.794903+00:00
-- url     : https://prove2.me/theorems/81936099-f3c5-5dab-a2ba-6f5032b37a64
-- title:
--   Half Weight: root of unity character periodic
-- statement:
--   The Half Weight construction uses the root of unity character periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L28-L37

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

theorem GlobalTheory.CompanionTheory.HalfWeight.root_of_unity_character_periodic (d : ℕ) (hd : 0 < d) (m k : ℤ) : e1 d (m + d * k) = e1 d m := by sorry
