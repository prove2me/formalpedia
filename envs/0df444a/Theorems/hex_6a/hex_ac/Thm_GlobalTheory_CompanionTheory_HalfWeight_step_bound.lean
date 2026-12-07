-- Prove2me | Theorems.hex_6a.hex_ac.Thm_GlobalTheory_CompanionTheory_HalfWeight_step_bound
-- name    : GlobalTheory.CompanionTheory.HalfWeight.step_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:31.573823+00:00
-- url     : https://prove2.me/theorems/6aac2f18-fa9c-5f71-810b-6e667fab02cc
-- title:
--   Half Weight: step bound
-- statement:
--   The Half Weight construction uses the step bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierContinuationDecay.lean#L50-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierContinuationDecay.lean#L50-L97

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_96.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierContinuationDecay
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

theorem GlobalTheory.CompanionTheory.HalfWeight.step_bound {n₁ n₂ p₁ p₂ c₁ c₂ D y x : ℝ} (m : ℕ) (hD : 0 ≤ D) (hy : 0 ≤ y) (hx : 0 < x)
    (hn₁0 : 0 ≤ n₁) (hn₂0 : 0 ≤ n₂) (hp₁0 : 0 ≤ p₁) (hp₂0 : 0 ≤ p₂)
    (hn₁ : n₁ ≤ 2 * (D + 1) * Real.exp y) (hn₂ : n₂ ≤ 2 * (D + 1) * Real.exp y)
    (hp₁ : p₁ ≤ c₁ * Real.exp (c₁ * y) / x ^ m) (hp₂ : p₂ ≤ c₂ * Real.exp (c₂ * y) / x ^ m) :
    (n₁ * p₁ + n₂ * p₂) / (2 * Real.pi * x) ≤
      (4 * (D + 1) * (|c₁| + |c₂|) + (|c₁| + |c₂|) + 1) *
        Real.exp ((4 * (D + 1) * (|c₁| + |c₂|) + (|c₁| + |c₂|) + 1) * y) / x ^ (m + 1) := by sorry
