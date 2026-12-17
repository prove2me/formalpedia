-- Prove2me | Theorems.hex_49.hex_4d.Thm_Sublemma_MO_mo_358119
-- name    : Sublemma.MO.mo_358119
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:52.72916+00:00
-- url     : https://prove2.me/theorems/494de6a3-e068-57ea-9225-c77ae654e7f1
-- title:
--   Admissible tuples with a given last element
-- statement:
--   # Admissible tuples with a given last element
--   A tuple (0, h_1, ..., h_{k-1}) with 0 < h_1 < ... < h_{k-1} is admissible when no prime q
--   divides p(p+h_1)...(p+h_{k-1}) for every large prime p, that is, for every prime q there is a
--   residue class r modulo q such that none of r, r+h_1, ..., r+h_{k-1} is divisible by q.
--   The question lists the admissible tuples with last element 6, namely (0,6), (0,2,6), (0,4,6),
--   and with last element 8, namely (0,8), (0,2,8), (0,6,8), (0,2,6,8). This file formalizes the
--   two counts from these examples: there are exactly 3 admissible tuples (as finite sets
--   containing 0) with largest element 6, and exactly 4 with largest element 8. The general
--   question about the exact number for arbitrary last element is not formalized.
--
--   Source: https://mathoverflow.net/questions/358119
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/358119

import Mathlib
import Definitions.hex_7d.hex_a6.Def_Sublemma_Rem_mo_358119

set_option autoImplicit false

open Problem
open Classical

namespace Sublemma.MO
theorem mo_358119 :
    ((Finset.range 7).powerset.filter (fun S => 0 ∈ S ∧ 6 ∈ S ∧ Adm S)).card = 3 ∧
    ((Finset.range 9).powerset.filter (fun S => 0 ∈ S ∧ 8 ∈ S ∧ Adm S)).card = 4 := by sorry
end Sublemma.MO
