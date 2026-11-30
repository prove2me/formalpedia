-- Prove2me | Theorems.hex_ac.hex_66.Thm_GlobalTheory_T_unitaryDoubleCosetClasses_finite_card_le
-- name    : GlobalTheory.T.unitaryDoubleCosetClasses_finite_card_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:32:13.672157+00:00
-- url     : https://prove2.me/theorems/ac66a915-9fd5-5a93-bac7-7cbe83c823f7
-- title:
--   T: unitary Double Coset Classes finite card le
-- statement:
--   The T construction uses the unitary Double Coset Classes finite card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryDoubleCosetClassesFiniteCardLeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryDoubleCosetClassesFiniteCardLeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryDoubleCosetClasses_finite_card_le : ∀ (D : D7) (N : ℕ), Finite (Cls D N (intG D N)) ∧ (Nat.card (Cls D N (intG D N)) : ℝ) ≤ (12 * (fF D : ℝ) ^ 2 * (N : ℝ) ^ 4 * D.host.rdE ^ 2) ^ (6 * fF D * N ^ 2) ∧ ∀ J : Subgroup (GA D N), J ≤ intG D N → J.relIndex (intG D N) ≠ 0 → Finite (Cls D N J) ∧ Nat.card (Cls D N J) ≤ Nat.card (Cls D N (intG D N)) * J.relIndex (intG D N) := by sorry
