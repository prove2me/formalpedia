-- Prove2me | Theorems.hex_96.hex_47.Thm_GlobalTheory_T_unitaryJ_map_conj_eq_smul_of_normalizing
-- name    : GlobalTheory.T.unitaryJ_map_conj_eq_smul_of_normalizing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:51:53.890127+00:00
-- url     : https://prove2.me/theorems/9647589b-4f81-55e5-aa5c-d5ad132bafc8
-- title:
--   T: unitary J map conj eq smul of normalizing
-- statement:
--   The T construction uses the unitary J map conj eq smul of normalizing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJMapConjEqSmulOfNormalizingStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJMapConjEqSmulOfNormalizingStatement.lean#L6-L7

import Mathlib
import Definitions.hex_aa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJMapConjEqSmulOfNormalizing
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_b7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJMapConjEqSmulOfNormalizingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryJ_map_conj_eq_smul_of_normalizing : ∀ (n : ℕ) (ε : Fin n → Bool) (S : Subgroup (Formalism.REAL.UJ ε)) (μ : Measure (Formalism.REAL.UJ ε)), IsClosed (S : Set (Formalism.REAL.UJ ε)) → μ (S : Set (Formalism.REAL.UJ ε))ᶜ = 0 → (∀ s ∈ S, μ.map (fun g => s * g) = μ) → IsFiniteMeasureOnCompacts μ → μ ≠ 0 → ∀ m : Formalism.REAL.UJ ε, (∀ g, g ∈ S ↔ m * g * m⁻¹ ∈ S) → ∃ c : NNReal, μ.map (fun u => m * u * m⁻¹) = (c : ENNReal) • μ := by sorry
