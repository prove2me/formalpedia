-- Prove2me | Theorems.hex_d6.hex_0c.Thm_Sublemma_MO_mo_291080
-- name    : Sublemma.MO.mo_291080
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:07.17018+00:00
-- url     : https://prove2.me/theorems/d60ccbef-8ec8-5588-8b0a-ee7e14c8d901
-- title:
--   A representation function that is not multiplicative
-- statement:
--   # A representation function that is not multiplicative
--   For the question about the functions rₛ,ₖ and Song's hypotheses, this
--   shows r₂,₁ is not multiplicative: it takes values 1, 2, and 5 at the
--   coprime arguments 2, 3, and their product 6. We count ordered pairs of
--   positive integers, as in the question.
--   Source: https://mathoverflow.net/questions/291080
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/291080

import Mathlib
import Definitions.hex_01.hex_69.Def_Sublemma_Rem_mo_291080

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_291080 : r 2 = 1 ∧ r 3 = 2 ∧ r 6 = 5 ∧ Nat.Coprime 2 3 ∧
    r (2*3) ≠ r 2 * r 3 := by sorry
end Sublemma.MO
