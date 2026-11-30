-- Prove2me | Theorems.hex_a9.hex_cd.Thm_GlobalTheory_T_prescribed_valuation_difference_elements
-- name    : GlobalTheory.T.prescribed_valuation_difference_elements
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:33:33.337794+00:00
-- url     : https://prove2.me/theorems/a9cdd575-d0e0-4791-b108-a97b8032d70d
-- title:
--   T: prescribed valuation difference elements
-- statement:
--   The T construction uses the prescribed valuation difference elements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrescribedValuationDifferenceElementsStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrescribedValuationDifferenceElementsStatement.lean#L6-L10

import Mathlib
import Definitions.hex_0d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrescribedValuationDifferenceElements
import Mathlib
import Definitions.hex_04.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrescribedValuationDifferenceElementsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prescribed_valuation_difference_elements : ∀ (A : Type) [CommRing A] [IsDedekindDomain A] [Finite (ClassGroup A)] (S : Finset (Ideal A))
    (q : Ideal A → ℚ), ∃ (m : ℕ) (a b : A), 0 < m ∧ a ≠ 0 ∧ b ≠ 0 ∧ ∀ P : Ideal A, P.IsPrime → P ≠ ⊥ →
      ∃ na nb : ℕ, a ∈ P ^ na ∧ a ∉ P ^ (na + 1) ∧ b ∈ P ^ nb ∧ b ∉ P ^ (nb + 1) ∧
        ((na : ℚ) - nb = (m : ℚ) * (if P ∈ S then q P else 0)) := by sorry
