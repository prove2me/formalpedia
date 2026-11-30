-- Prove2me | Theorems.hex_b8.hex_37.Thm_P2M_GlobalTheory_T_exists_measurable_coset_section__d2f46f46bdc9
-- name    : P2M_GlobalTheory_T_exists_measurable_coset_section__d2f46f46bdc9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:58:57.659689+00:00
-- url     : https://prove2.me/theorems/b837202e-c9dd-4e8a-9356-806aa3f7dfbd
-- title:
--   P2 M Global Theory T exists measurable coset section  d2f46f46bdc9: P2 M Global Theory T exists measurable coset section  d2f46f46bdc9
-- statement:
--   The P2 M Global Theory T exists measurable coset section  d2f46f46bdc9 construction uses the P2 M Global Theory T exists measurable coset section  d2f46f46bdc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasurableCosetSectionStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasurableCosetSectionStatement.lean#L5-L6

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCosetSection
import Definitions.hex_2b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCosetSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_measurable_coset_section__d2f46f46bdc9 : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G] (L : Subgroup G), IsClosed (L : Set G) → ∃ σ : G → G, Measurable σ ∧ (∀ x, σ x * x⁻¹ ∈ L) ∧ ∀ l ∈ L, ∀ x, σ (l * x) = σ x := by sorry

alias «GlobalTheory».«T».«exists_measurable_coset_section'» := P2M_GlobalTheory_T_exists_measurable_coset_section__d2f46f46bdc9
