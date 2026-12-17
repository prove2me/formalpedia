-- Prove2me | Theorems.hex_ce.hex_51.Thm_Sublemma_MO_mo_223156
-- name    : Sublemma.MO.mo_223156
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:36:05.343781+00:00
-- url     : https://prove2.me/theorems/ce513e57-be00-569d-96fd-759f37030b51
-- title:
--   Mixed sums of three k-th powers
-- statement:
--   # Mixed sums of three k-th powers
--   For k >= 2 let S_k = { +-x^k +-y^k +-z^k : x, y, z integers } with independent signs. The
--   question notes S_2 = Z via 2m = (m+1)^2 - m^2 - 1 and 2m+1 = (m+3)^2 - (m+2)^2 - 4, and lists
--   congruence obstructions for S_3, ..., S_7 found "by congruence computation". The question's
--   actual ask (conjectures and computations for k > 3) is NOT formalized.
--
--   CORRECTION: some listed obstructions are false as printed, e.g. -3 = -1^4 - 1^4 - 1^4 lies in
--   S_4 and is congruent to 5 mod 8, so S_4 only avoids the residue 4 mod 8; and for k = 6 the
--   residues 6 and 7 mod 9 and 4, 5 mod 7 occur (S_6 mod 7 avoids nothing; mod 8 it avoids only 4;
--   mod 9 it avoids exactly 4 and 5). This file formalizes: S_2 = Z (the two identities of the
--   question), and for the congruence obstructions the correct versions: k=3 mod 9 avoids 4,5;
--   k=4 mod 8 avoids 4; k=5 mod 11 avoids 4,5,6,7; k=6 mod 9 avoids 4,5; k=6 mod 13 avoids
--   4..9; k=7 mod 29 avoids 8,9,20,21; k=7 mod 43 avoids 10,16,17,26,27,33; k=7 mod 49 avoids
--   4,9,15,22,23,24,25,26,27,34,40,45 (all as printed in the question where it is correct).
--
--   Source: https://mathoverflow.net/questions/223156
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/223156

import Mathlib
import Definitions.hex_1e.hex_95.Def_Sublemma_Rem_mo_223156

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_223156 : S 2 = Set.univ ∧ Avoids 3 9 [4, 5] ∧ Avoids 4 8 [4] ∧ Avoids 5 11 [4, 5, 6, 7] ∧
    Avoids 6 9 [4, 5] ∧ Avoids 6 13 [4, 5, 6, 7, 8, 9] ∧ Avoids 7 29 [8, 9, 20, 21] ∧
    Avoids 7 43 [10, 16, 17, 26, 27, 33] ∧
    Avoids 7 49 [4, 9, 15, 22, 23, 24, 25, 26, 27, 34, 40, 45] := by sorry
end Sublemma.MO
