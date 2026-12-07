-- Prove2me | Theorems.hex_a3.hex_f9.Thm_GlobalTheory_CompanionTheory_RSEuler_tsum_norm_le
-- name    : GlobalTheory.CompanionTheory.RSEuler.tsum_norm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:06.42698+00:00
-- url     : https://prove2.me/theorems/a3f9d2f5-1810-5b2a-aede-dd643c5092b7
-- title:
--   RSEuler: tsum norm le
-- statement:
--   The RSEuler construction uses the tsum norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L40-L57

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Nat Finset

theorem GlobalTheory.CompanionTheory.RSEuler.tsum_norm_le (g : ℕ → ℝ) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hg0 : g 0 ≤ 1)
    (hg : ∀ n, 0 ≤ g n) (hb : ∀ n, g n ≤ ((n : ℝ) + 1) ^ 2 * x ^ n) :
    Summable g ∧ ∑' n, g n ≤ 1 + cst * x := by sorry
