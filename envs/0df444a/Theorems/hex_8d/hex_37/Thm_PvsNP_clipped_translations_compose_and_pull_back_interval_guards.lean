-- Prove2me | Theorems.hex_8d.hex_37.Thm_PvsNP_clipped_translations_compose_and_pull_back_interval_guards
-- name    : PvsNP.clipped_translations_compose_and_pull_back_interval_guards
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:33:02.617433+00:00
-- url     : https://prove2.me/theorems/8d37297f-260d-55d3-99ae-aa0aebf6637a
-- title:
--   Clipped integer translations compose and pull back interval guards
-- statement:
--   A clipped translation shifts an integer and then clamps it to a fixed ordered interval. Two such maps compose to one clipped translation. Its shift is the sum of the shifts, and its clipping endpoints are the images of the first clipping endpoints under the second map. The preimage of an interval guard is then determined by testing overlap with the clipping endpoints and imposing only the shifted guard bounds for sides where the original guard cuts through the clipping interval.
--
--   These formulas allow a repeated sequence of saturating updates and interval guards to be summarized without expanding every step.
-- source:
--   Exact evaluation of compressed dependency trees with linear contexts, section Compact nonlinear summaries for clamped motion, recorded-diagonal-linear-tree-contexts.md.

import Mathlib

set_option autoImplicit false

theorem PvsNP.clipped_translations_compose_and_pull_back_interval_guards (innerLo innerHi innerShift outerLo outerHi outerShift x guardLo guardHi : ℤ)
    (innerOrdered : innerLo ≤ innerHi) (outerOrdered : outerLo ≤ outerHi) :
    let clip := fun (lo hi z : ℤ) => min hi (max lo z)
    let outer := fun y => clip outerLo outerHi (y + outerShift)
    (outer (clip innerLo innerHi (x + innerShift)) =
      clip (outer innerLo) (outer innerHi) (x + (innerShift + outerShift))) ∧
    ((guardLo ≤ outer x ∧ outer x ≤ guardHi) ↔
      guardLo ≤ outerHi ∧ outerLo ≤ guardHi ∧
      (guardLo ≤ outerLo ∨ guardLo - outerShift ≤ x) ∧
      (outerHi ≤ guardHi ∨ x ≤ guardHi - outerShift)) := by sorry
