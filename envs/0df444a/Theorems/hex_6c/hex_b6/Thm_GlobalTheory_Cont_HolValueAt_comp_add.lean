-- Prove2me | Theorems.hex_6c.hex_b6.Thm_GlobalTheory_Cont_HolValueAt_comp_add
-- name    : GlobalTheory.Cont.HolValueAt.comp_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:24:19.89863+00:00
-- url     : https://prove2.me/theorems/6cb66f22-e70b-5914-a8e9-510a716e2b98
-- title:
--   Hol Value At: comp add
-- statement:
--   The Hol Value At construction uses the comp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L548-L550
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L548-L550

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

theorem GlobalTheory.Cont.HolValueAt.comp_add {z : ℂ} (a : HolValueAt h (s₀ + z) c) : HolValueAt (fun s => h (s + z)) s₀ c := by sorry
