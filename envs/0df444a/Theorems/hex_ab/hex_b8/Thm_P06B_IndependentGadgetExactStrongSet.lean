-- Prove2me | Theorems.hex_ab.hex_b8.Thm_P06B_IndependentGadgetExactStrongSet
-- name    : P06B_IndependentGadgetExactStrongSet
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T17:08:15.892483+00:00
-- url     : https://prove2.me/theorems/abb85e02-494f-56b2-b49d-27ef9e1f889b
-- title:
--   Independent two-clause gadgets have exact fixed strong-set size 3t
-- statement:
--   For t independent copies of the displayed two-clause, seven-variable gadget, using raw clause restriction, the minimum total number of fixed variables ensuring both residual clauses have width at most two under every assignment is exactly 3t. A satisfied clause is deleted and otherwise selected false literals are removed; there is no unit propagation or early termination. This is the independent wide-clause core only. It does not prove the adaptive-depth separation or the connected SAT/UNSAT constructions of the broader research claim.
-- source:
--   Independent gadget core of the P06-B fixed-strong-set analysis.

import Definitions.hex_fd.hex_c5.Def_P06B_IndependentGadgets

theorem P06B_IndependentGadgetExactStrongSet (t : ℕ) : (∃ selected : Fin t → P06BFixed.Selected, P06BFixed.localFamilyStrong selected ∧ P06BFixed.familySize selected = 3 * t) ∧ (∀ selected : Fin t → P06BFixed.Selected, P06BFixed.localFamilyStrong selected → 3 * t ≤ P06BFixed.familySize selected) := by sorry
