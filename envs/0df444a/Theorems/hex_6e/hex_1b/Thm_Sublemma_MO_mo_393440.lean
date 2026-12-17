-- Prove2me | Theorems.hex_6e.hex_1b.Thm_Sublemma_MO_mo_393440
-- name    : Sublemma.MO.mo_393440
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:16.134565+00:00
-- url     : https://prove2.me/theorems/6e1b4082-cd3d-59f2-bdd8-3bc684bafc0c
-- title:
--   Symbol sets of contiguous substrings of a string using every symbol
-- statement:
--   # Symbol sets of contiguous substrings of a string using every symbol
--
--   For a string s of length n over an alphabet of m symbols in which every symbol occurs, f sends a
--   contiguous substring (including the empty one) to the set of symbols it contains, and the question
--   asks for the maximum cardinality of the image of f for fixed m and n; for m = n it recalls the
--   value 1 + n(n+1)/2. We formalize only small cases (1 <= m <= n <= 4): the maximum, over all
--   surjective strings s : Fin n -> Fin m, of the number of distinct symbol sets of substrings
--   `s[i..j)` with 0 <= i <= j <= n, is 2 (m = 1), 4 (m = 2), 7, 8 (m = 3, n = 3, 4) and 11
--   (m = n = 4); in particular 1 + n(n+1)/2 for m = n.
--
--   Source: https://mathoverflow.net/questions/393440
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/393440

import Mathlib
import Definitions.hex_23.hex_e5.Def_Sublemma_Rem_mo_393440

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_393440 :
    (best 1 1 = 2 ∧ best 1 2 = 2 ∧ best 1 3 = 2 ∧ best 1 4 = 2) ∧
    (best 2 2 = 4 ∧ best 2 3 = 4 ∧ best 2 4 = 4) ∧
    (best 3 3 = 7 ∧ best 3 4 = 8) ∧ best 4 4 = 11 := by sorry
end Sublemma.MO
