-- Prove2me | Theorems.hex_78.hex_ef.Thm_GlobalTheory_Cont_PoleLE_mul_hol
-- name    : GlobalTheory.Cont.PoleLE.mul_hol
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:20:12.563404+00:00
-- url     : https://prove2.me/theorems/78ef0514-bfa8-578d-acf9-e753b269e113
-- title:
--   Pole LE: mul hol
-- statement:
--   The Pole LE construction uses the mul hol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L552-L561
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L552-L561

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}

theorem GlobalTheory.Cont.PoleLE.mul_hol (a : PoleLE h s₀ k) (e : CoeffAt h s₀ (-k) c) (b : HolValueAt h' s₀ c') :
    PoleLE (fun s => h s * h' s) s₀ k ∧ CoeffAt (fun s => h s * h' s) s₀ (-k) (c * c') := by sorry
