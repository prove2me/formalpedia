-- Prove2me | Theorems.hex_a9.hex_a2.Thm_Gabric2026_lem_boundary_branching
-- name    : Gabric2026.lem_boundary_branching
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:02:03.091408+00:00
-- url     : https://prove2.me/theorems/a9a2c432-2b19-51f6-b11f-42db241ded6e
-- title:
--   Lemma 7: boundary branching in the palindrome tree
-- statement:
--   For a rich word over q letters: |E(w,eps)| <= q-1, and for every vertex r of the palindrome tree each child u has |E(w,u)| <= |E(w,r)| and the sum of |E(w,u)| over the children is at most 2|E(w,r)|.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Lemma 7

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem lem_boundary_branching (q : ℕ) (w : List (Fin q)) (hw : IsRich w) :
    (switches w []).card ≤ q - 1 ∧
    ∀ r ∈ insert [] (palFactors w),
      (∀ u ∈ palFactors w, lpps u = r → (switches w u).card ≤ (switches w r).card) ∧
      ∑ u ∈ (palFactors w).filter (fun u => lpps u = r), (switches w u).card
        ≤ 2 * (switches w r).card := by
  sorry

end Gabric2026
