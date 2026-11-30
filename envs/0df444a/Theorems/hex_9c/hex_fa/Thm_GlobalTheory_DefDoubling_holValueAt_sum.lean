-- Prove2me | Theorems.hex_9c.hex_fa.Thm_GlobalTheory_DefDoubling_holValueAt_sum
-- name    : GlobalTheory.DefDoubling.holValueAt_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:35:49.596567+00:00
-- url     : https://prove2.me/theorems/9cfad4ee-1e61-57c8-b4bf-61814e456a0d
-- title:
--   Def Doubling: hol Value At sum
-- statement:
--   The Def Doubling construction uses the hol Value At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L96-L103

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefDoubling
open MeasureTheory Filter Topology Set GlobalTheory.Eis GlobalTheory.Cont GlobalTheory.Doubling GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
variable {s₀ : ℂ}

theorem GlobalTheory.DefDoubling.holValueAt_sum {ι : Type} (T : Finset ι) {f : ι → ℂ → ℂ} {z : ι → ℂ}
    (h : ∀ j ∈ T, HolValueAt (f j) s₀ (z j)) : HolValueAt (fun s => ∑ j ∈ T, f j s) s₀ (∑ j ∈ T, z j) := by sorry
