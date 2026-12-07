-- Prove2me | Theorems.hex_93.hex_88.Thm_PvsNP_MirroredPolynomialAlarm_exact_or_requires_full_support
-- name    : PvsNP.MirroredPolynomialAlarm.exact_or_requires_full_support
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T10:47:05.413002+00:00
-- url     : https://prove2.me/theorems/9388fc48-ae52-503b-b00d-bb2c34c34eb4
-- title:
--   The exact squarefree polynomial of an OR has the whole observed set as a term
-- statement:
--   Fix a nonempty set of observed Boolean variables. Let coefficients over the two-element field describe a squarefree polynomial. Suppose evaluation on every Boolean assignment is one precisely when at least one observed variable is one. Prove that the coefficient of the monomial of all observed variables is one.
-- source:
--   The Boolean OR polynomial and uniqueness of the algebraic normal form.

import Mathlib

set_option autoImplicit false

theorem PvsNP.MirroredPolynomialAlarm.exact_or_requires_full_support {I : Type} [Fintype I] [DecidableEq I] (coefficient : Finset I → ZMod 2)
    (observed : Finset I) (nonempty : observed.Nonempty)
    (exactOnCube : ∀ active : Finset I,
      (∑ support ∈ active.powerset, coefficient support) =
        if (active ∩ observed).Nonempty then 1 else 0) :
    coefficient observed = 1 := by sorry
