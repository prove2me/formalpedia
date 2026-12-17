-- Prove2me | Theorems.hex_c6.hex_47.Thm_Sublemma_MO_mo_447507
-- name    : Sublemma.MO.mo_447507
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:49.016659+00:00
-- url     : https://prove2.me/theorems/c647db9a-2e8d-5749-8d9f-78559cb89b67
-- title:
--   Root counts for a one-variable equation over F₇
-- statement:
--   # Root counts for a one-variable equation over F₇
--
--   For s = 1 and p = 7 in the question, this gives the exact number of
--   solutions for every nonzero parameter u. The set being counted is defined
--   by the equation in the question, not by the case formula.
--
--   Source: https://mathoverflow.net/questions/447507
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/447507

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_447507 : ∀ u : ZMod 7, u ≠ 0 →
    (Finset.univ.filter (fun x : ZMod 7 => (1 - x) * (1 - x) = u * x)).card =
      if u = 3 then 1 else if u = 4 ∨ u = 6 then 2 else 0 := by sorry
end Sublemma.MO
