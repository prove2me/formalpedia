-- Prove2me | Theorems.hex_87.hex_57.Thm_GlobalTheory_T_closedSubgroupBesselUnitary_haar_unique
-- name    : GlobalTheory.T.closedSubgroupBesselUnitary_haar_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:43:46.434736+00:00
-- url     : https://prove2.me/theorems/87578268-bfe4-517f-8d15-22d81c6a7aec
-- title:
--   T: closed Subgroup Bessel Unitary haar unique
-- statement:
--   The T construction uses the closed Subgroup Bessel Unitary haar unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClosedSubgroupBesselUnitaryHaarUniqueStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClosedSubgroupBesselUnitaryHaarUniqueStatement.lean#L7-L8

import Mathlib
import Definitions.hex_48.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselUnitaryHaarUnique
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_66.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselUnitaryHaarUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.closedSubgroupBesselUnitary_haar_unique : ∀ (k r : ℕ) (S : Set (Mat k r)) (μ μ' : Measure (Mt k r)), IsClosedSub k r S → IsHaarOn S μ → IsHaarOn S μ' → ∃ c : ENNReal, 0 < c ∧ c < ⊤ ∧ μ' = c • μ := by sorry
