-- Prove2me | Theorems.hex_b8.hex_a2.Thm_GlobalTheory_T_twoFlagsGramNumber_and_fibre_sets_measurable
-- name    : GlobalTheory.T.twoFlagsGramNumber_and_fibre_sets_measurable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:20:32.248246+00:00
-- url     : https://prove2.me/theorems/b8a25f30-e083-546c-9208-f4b0b85a9ce4
-- title:
--   T: two Flags Gram Number and fibre sets measurable
-- statement:
--   The T construction uses the two Flags Gram Number and fibre sets measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberAndFibreSetsMeasurableStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberAndFibreSetsMeasurableStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberAndFibreSetsMeasurable
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_0c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberAndFibreSetsMeasurableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twoFlagsGramNumber_and_fibre_sets_measurable : ∀ (k r : ℕ) (z z' : (Fin (2 * r + k + 1) → ℂ)) (γ : Mat k r), γ ∈ GG k r → Measurable (Set.indicator {x : Mt k r | Matrix.of x ∈ GG k r} fun x => Yv k r z z' γ (Matrix.of x)) ∧ ∀ R₀ y : ℝ, MeasurableSet (Eset k r z z' γ R₀ y) := by sorry
