-- Prove2me | Theorems.hex_98.hex_2d.Thm_GlobalTheory_CompanionTheory_TaylorGlobal_hasSum_taylor_of_exp_bounds
-- name    : GlobalTheory.CompanionTheory.TaylorGlobal.hasSum_taylor_of_exp_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:52:24.964782+00:00
-- url     : https://prove2.me/theorems/982de668-cb46-4339-81d5-eae35c19b374
-- title:
--   Taylor Global: has Sum taylor of exp bounds
-- statement:
--   The Taylor Global construction uses the has Sum taylor of exp bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumTaylorOfExpBounds.lean#L7-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumTaylorOfExpBounds.lean#L7-L105

import Mathlib
import Definitions.hex_a9.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumTaylorOfExpBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TaylorGlobal

theorem GlobalTheory.CompanionTheory.TaylorGlobal.hasSum_taylor_of_exp_bounds (n : ℕ) (c : (Fin n → ℝ) → ℂ) (C R M : ℝ)
    (hc : ContDiff ℝ ⊤ c)
    (hb : ∀ (k : ℕ) (H v : Fin n → ℝ),
      ‖iteratedFDeriv ℝ k c H (fun _ => v)‖ ≤ M * (C * ‖v‖) ^ k * Real.exp (R * ‖H‖))
    (H h : Fin n → ℝ) :
    HasSum (fun k : ℕ => ((Nat.factorial k : ℂ))⁻¹ * iteratedFDeriv ℝ k c H (fun _ => h))
      (c (H + h)) := by sorry
