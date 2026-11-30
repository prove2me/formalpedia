-- Prove2me | Theorems.hex_94.hex_cb.Thm_GlobalTheory_bruhat_weight_exists
-- name    : GlobalTheory.bruhat_weight_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:13:57.599378+00:00
-- url     : https://prove2.me/theorems/94cbdced-be43-4f7b-b810-65bcb7939200
-- title:
--   Global Theory: bruhat weight exists
-- statement:
--   The Global Theory construction uses the bruhat weight exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPositiveAveragingFunction.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPositiveAveragingFunction.lean#L7-L38

import Mathlib
import Definitions.hex_37.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveAveragingFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal Pointwise
open GlobalTheory

theorem GlobalTheory.bruhat_weight_exists : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G) (μP : Measure P),
    IsClosed (P : Set G) → IsCompact (K : Set G) → μP.IsHaarMeasure → (∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) →
    ∃ b : G → ℝ≥0∞, Measurable b ∧ ∀ g : G, (∫⁻ q : P, b ((q : G) * g) ∂μP) ≠ 0 ∧ (∫⁻ q : P, b ((q : G) * g) ∂μP) ≠ ∞ := by sorry
