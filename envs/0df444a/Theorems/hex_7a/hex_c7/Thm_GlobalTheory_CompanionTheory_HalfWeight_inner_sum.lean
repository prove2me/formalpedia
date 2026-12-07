-- Prove2me | Theorems.hex_7a.hex_c7.Thm_GlobalTheory_CompanionTheory_HalfWeight_inner_sum
-- name    : GlobalTheory.CompanionTheory.HalfWeight.inner_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:54.352015+00:00
-- url     : https://prove2.me/theorems/7ac7c6f7-de76-5b60-8d56-c5c382c05b39
-- title:
--   Half Weight: inner sum
-- statement:
--   The Half Weight construction uses the inner sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L127-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L127-L153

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

theorem GlobalTheory.CompanionTheory.HalfWeight.inner_sum (M d : ℕ) (hd : 0 < d) (a b c' n : ℤ) (hcop : IsCoprime (M : ℤ) (d : ℤ))
    (hyp : a * d - b * (4 * (M : ℤ) ^ 2 * c') = 1) :
    ∑ x ∈ range d, e1 d (b * (M : ℤ) ^ 2 * (x : ℤ) ^ 2 + n * x) = e1 d (c' * n ^ 2) * GS b d := by sorry
