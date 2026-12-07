-- Prove2me | Theorems.hex_95.hex_ab.Thm_GlobalTheory_CompanionTheory_SquareRootCount_sum_coprime_eq
-- name    : GlobalTheory.CompanionTheory.SquareRootCount.sum_coprime_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:57.035488+00:00
-- url     : https://prove2.me/theorems/95ab0f79-8f04-52e7-bfb1-1b32eef1ca77
-- title:
--   Square Root Count: sum coprime eq
-- statement:
--   The Square Root Count construction uses the sum coprime eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L73-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L73-L124

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountEqCardZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareRootCount

theorem GlobalTheory.CompanionTheory.SquareRootCount.sum_coprime_eq {d : ℕ} (hd : 0 < d) (f : ℕ → ℂ) :
    ∑ r ∈ (range d).filter (fun r : ℕ => Nat.Coprime r d), f r
      = ∑ g ∈ d.divisors, (ArithmeticFunction.moebius g : ℂ) * ∑ r ∈ range (d / g), f (g * r) := by sorry
