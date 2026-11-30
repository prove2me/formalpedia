-- Prove2me | Theorems.hex_65.hex_24.Thm_GlobalTheory_T_right_invariant_eq_smul_left_invariant_probability
-- name    : GlobalTheory.T.right_invariant_eq_smul_left_invariant_probability
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:49:18.933136+00:00
-- url     : https://prove2.me/theorems/6524196e-75d0-55e6-9fd2-d8c50a256690
-- title:
--   T: right invariant eq smul left invariant probability
-- statement:
--   The T construction uses the right invariant eq smul left invariant probability property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RightInvariantEqSmulLeftInvariantProbabilityStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RightInvariantEqSmulLeftInvariantProbabilityStatement.lean#L6-L7

import Mathlib
import Definitions.hex_30.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightInvariantEqSmulLeftInvariantProbability
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_6d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightInvariantEqSmulLeftInvariantProbabilityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.right_invariant_eq_smul_left_invariant_probability : ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul₂ G] (K : Set G) (μ ν : Measure G) [SFinite μ] [SFinite ν], μ Kᶜ = 0 → ν Kᶜ = 0 → μ Set.univ = 1 → (∀ k ∈ K, μ.map (fun g => k * g) = μ) → (∀ k ∈ K, ν.map (fun g => g * k) = ν) → ν = ν Set.univ • μ := by sorry
