-- Prove2me | Theorems.hex_c9.hex_1d.Thm_GlobalTheory_Cont_Continues_holValueAt
-- name    : GlobalTheory.Cont.Continues.holValueAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:35:05.980181+00:00
-- url     : https://prove2.me/theorems/c91d9ab7-37bb-5cac-b7e5-6515d8a2d395
-- title:
--   Continues: hol Value At
-- statement:
--   The Continues construction uses the hol Value At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L468-L475
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L468-L475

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

theorem GlobalTheory.Cont.Continues.holValueAt (a : Continues h) (hU : IsPreconnected U) (hσ : rightOf σ ⊆ U) (b : AnalyticOnNhd ℂ H U)
    (e : EqRight H h) (hs : s₀ ∈ U) : HolValueAt h s₀ (H s₀) := by sorry
