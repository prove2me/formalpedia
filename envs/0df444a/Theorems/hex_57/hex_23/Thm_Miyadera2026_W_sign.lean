-- Prove2me | Theorems.hex_57.hex_23.Thm_Miyadera2026_W_sign
-- name    : Miyadera2026.W_sign
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:32:57.039392+00:00
-- url     : https://prove2.me/theorems/57236e9c-f3d7-5a00-9b61-ee9cd7363442
-- title:
--   Theorem 5.1: sign pattern of W
-- statement:
--   For $n\ge7$: $W_i(n)<0$ if $i=2$ or $i=n-3$, and $W_i(n)>0$ otherwise. Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Theorem 5.1

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem W_sign (n : ℕ) (hn : 7 ≤ n) (i : Fin n) :
    ((i.val = 2 ∨ i.val + 3 = n) → W n i < 0) ∧ (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < W n i) := by sorry

end Miyadera2026
