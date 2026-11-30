-- Prove2me | Theorems.hex_a2.hex_d0.Thm_GlobalTheory_Cont_HolValueAt_analyticAt_cont
-- name    : GlobalTheory.Cont.HolValueAt.analyticAt_cont
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:35:04.042189+00:00
-- url     : https://prove2.me/theorems/a2d08ddc-e269-596d-8245-e41b329d46a8
-- title:
--   Hol Value At: analytic At cont
-- statement:
--   The Hol Value At construction uses the analytic At cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L615-L627
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L615-L627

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

theorem GlobalTheory.Cont.HolValueAt.analyticAt_cont (a : HolValueAt h s₀ c) : AnalyticAt ℂ (cont h) s₀ := by sorry
