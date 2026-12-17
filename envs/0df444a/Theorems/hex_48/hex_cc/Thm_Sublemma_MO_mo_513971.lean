-- Prove2me | Theorems.hex_48.hex_cc.Thm_Sublemma_MO_mo_513971
-- name    : Sublemma.MO.mo_513971
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:10.67911+00:00
-- url     : https://prove2.me/theorems/48cc2270-da95-5ba7-bc94-9b9b51d74d6d
-- title:
--   Mean convergence time of alternating lexicographic row and column sorting
-- statement:
--   # Mean convergence time of alternating lexicographic row and column sorting
--
--   Source: https://mathoverflow.net/questions/513971
--   Credit: @zarnab222-dev
--
--   This states the case n = 3 of the worst-case claim in the question: for an n x n
--   binary matrix A, alternately sort the rows (step 1) and the columns (step 2), and so on, into
--   increasing lexicographic order, and let T(A) be the least t >= 1 with A^(t) fixed by both sorts.
--   The question asserts: The exact deterministic worst case is max T(A) = 2n - 3 for n >= 3.
--   Stated here, for n = 3 (so 2n - 3 = 3): every A is fixed by both sorts after 2n - 3 steps (equivalently
--   T(A) <= 2n - 3, since a matrix fixed by both sorts stays fixed), and some A is not fixed by both
--   sorts after any t steps with 1 <= t < 2n - 3 (so T(A) = 2n - 3). Conventions: entries are Bool
--   with false < true, rows and columns are compared lexicographically from their first entry, the
--   matrix is handled as its list of rows.
-- source:
--   https://mathoverflow.net/questions/513971

import Mathlib
import Definitions.hex_30.hex_f8.Def_Sublemma_Rem_mo_513971

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_513971 :
    (∀ A : Fin 3 → Fin 3 → Bool, Stable (iter (2 * 3 - 3) (toRows A))) ∧
    ∃ A : Fin 3 → Fin 3 → Bool, ∀ t, 1 ≤ t → t < 2 * 3 - 3 → ¬ Stable (iter t (toRows A)) := by sorry
end Sublemma.MO
