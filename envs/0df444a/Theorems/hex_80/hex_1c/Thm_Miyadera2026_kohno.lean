-- Prove2me | Theorems.hex_80.hex_1c.Thm_Miyadera2026_kohno
-- name    : Miyadera2026.kohno
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:49:02.160415+00:00
-- url     : https://prove2.me/theorems/801ca2c9-9602-5bae-881c-9290d774e8c2
-- title:
--   Theorem 7.1: Kohno's theorem
-- statement:
--   For every $n\ge7$: $D_i(n)<0$ if $i=2$ or $i=n-3$ and $D_i(n)>0$ otherwise, and the strategy answering false exactly at those two questions is the unique optimal strategy for the original puzzle (every admissible key with more true than false answers equally likely). Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Theorem 7.1

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem kohno (n : ℕ) (hn : 7 ≤ n) :
    (∀ i : Fin n, ((i.val = 2 ∨ i.val + 3 = n) → D n i < 0) ∧
      (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < D n i)) ∧
    IsUniqueOptimal (fun _ => 1) n (pattern n) := by sorry

end Miyadera2026
