-- Prove2me | Theorems.hex_b6.hex_02.Thm_GlobalTheory_T_isTwoSidedHaar_of_leftInvariant_probability_compactUnitary
-- name    : GlobalTheory.T.isTwoSidedHaar_of_leftInvariant_probability_compactUnitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:06:37.681046+00:00
-- url     : https://prove2.me/theorems/b6026176-1780-5888-b7d0-4c652e86148b
-- title:
--   T: is Two Sided Haar of left Invariant probability compact Unitary
-- statement:
--   The T construction uses the is Two Sided Haar of left Invariant probability compact Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTwoSidedHaarOfLeftInvariantProbabilityCompactUStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTwoSidedHaarOfLeftInvariantProbabilityCompactUStatement.lean#L7-L8

import Mathlib
import Definitions.hex_59.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTwoSidedHaarOfLeftInvariantProbabilityCompact
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_f6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTwoSidedHaarOfLeftInvariantProbabilityCompactUStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isTwoSidedHaar_of_leftInvariant_probability_compactUnitary : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μ : Measure (Mt k r)), inWb k r z → 0 < Tz k r z → Formalism.MainNotions.S.IsHaarOn (UWset k r z) μ → μ Set.univ = 1 → B.IsHaarOn (UWset k r z) μ := by sorry
