-- Prove2me | Theorems.hex_56.hex_d1.Thm_PvsNP_BooleanDegreeSupport_nonzero_support_card_lower
-- name    : PvsNP.BooleanDegreeSupport.nonzero_support_card_lower
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T06:32:36.666116+00:00
-- url     : https://prove2.me/theorems/56d17854-fa0b-4d5d-a725-315d887e57c6
-- title:
--   The binary Reed–Muller support bound from Boolean coefficient sums
-- statement:
--   Let a nonzero Boolean function on the subsets of a finite n-element set have zero Boolean multilinear coefficients in all degrees above d. Its support contains at least 2^(n−d) points. The coefficients are expressed as the parity sums on subcubes through the empty set.
-- source:
--   The minimum-weight bound for binary Reed–Muller codes, expressed using Boolean coefficient sums.

import Mathlib

set_option autoImplicit false

open scoped BigOperators

theorem PvsNP.BooleanDegreeSupport.nonzero_support_card_lower {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → ZMod 2) (degree : ℕ)
    (degreeBound : ∀ term : Finset I, degree < term.card → (∑ point ∈ term.powerset, f point) = 0)
    (nonzero : ∃ point, f point ≠ 0) :
    2 ^ (Fintype.card I - degree) ≤
      (Finset.univ.filter fun point => f point ≠ 0).card := by sorry
