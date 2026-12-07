-- Prove2me | Theorems.hex_c3.hex_00.Thm_LawsOfForm_iterant_square_root
-- name    : LawsOfForm.iterant_square_root
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:57:23.383943+00:00
-- url     : https://prove2.me/theorems/c30034c9-5ee6-53ab-a2cf-6e9f137042e3
-- title:
--   Kauffman's iterants — The square root of minus one is a polarity after a delay
-- statement:
--   With the delay D[a, b] = [b, a], the iterant i[a, b] = σD[a, b] is [-b, a], and doing it twice negates: ii = -1. On Boolean iterants, the polarity after the delay is (a, b) to (b crossed, a): twice it crosses both components, four times it is nothing, and it moves every pair. Negation with a delay fixes the two imaginary Boolean values I = [1, 0] and J = [0, 1], and exactly the pairs whose components differ.
-- source:
--   L. H. Kauffman, 'Space and Time in Computation and Discrete Physics' (2010), sections 5 and 6.

import Definitions.hex_c9.hex_53.Def_LawsOfForm_Iterants

set_option autoImplicit false

namespace LawsOfForm
theorem iterant_square_root :
    (∀ {R : Type} [Ring R] (x : R × R), iShift x = (-x.2, x.1) ∧ iShift (iShift x) = -x) ∧
    (∀ x : Bool × Bool, turnFirst (delay x) = (!x.2, x.1)) ∧
    (∀ x : Bool × Bool, turnFirst (delay (turnFirst (delay x))) = (!x.1, !x.2)) ∧
    (∀ x : Bool × Bool,
      turnFirst (delay (turnFirst (delay (turnFirst (delay (turnFirst (delay x))))))) = x) ∧
    (∀ x : Bool × Bool, turnFirst (delay x) ≠ x) ∧
    negDelay (true, false) = (true, false) ∧ negDelay (false, true) = (false, true) ∧
    (∀ x : Bool × Bool, negDelay x = x ↔ x.1 = !x.2) := by sorry
end LawsOfForm
