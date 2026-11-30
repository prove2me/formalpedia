-- Prove2me | Theorems.hex_7a.hex_90.Thm_GlobalTheory_exists_measurable_invariant_index
-- name    : GlobalTheory.exists_measurable_invariant_index
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:19.47725+00:00
-- url     : https://prove2.me/theorems/7a903883-e85c-5467-a9a5-eda27154cc3d
-- title:
--   Global Theory: exists measurable invariant index
-- statement:
--   The Global Theory construction uses the exists measurable invariant index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasurableCosetSection.lean#L9-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasurableCosetSection.lean#L9-L39

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCosetSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open Filter Topology

theorem GlobalTheory.exists_measurable_invariant_index {G : Type} [Group G] [MetricSpace G]
    [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] (L : Subgroup G) (y : ℕ → G)
    (r : ℝ) (Q : ℕ → G → Prop) (hQm : ∀ n, MeasurableSet {x | Q n x})
    (hQi : ∀ n, ∀ l ∈ L, ∀ x, Q n (l * x) ↔ Q n x)
    (hex : ∀ x, ∃ n, (∃ l ∈ L, dist (y n) (l * x) < r) ∧ Q n x) :
    ∃ s : G → ℕ, Measurable s ∧ (∀ x, ∃ l ∈ L, dist (y (s x)) (l * x) < r) ∧
      (∀ l ∈ L, ∀ x, s (l * x) = s x) ∧ ∀ x, Q (s x) x := by sorry
