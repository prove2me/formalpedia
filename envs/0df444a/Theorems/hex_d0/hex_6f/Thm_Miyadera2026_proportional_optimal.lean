-- Prove2me | Theorems.hex_d0.hex_6f.Thm_Miyadera2026_proportional_optimal
-- name    : Miyadera2026.proportional_optimal
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:59:19.949512+00:00
-- url     : https://prove2.me/theorems/d06f2fab-360e-5165-a061-f76a9de135ca
-- title:
--   Corollary 5.2: optimal strategy for the proportional teacher
-- statement:
--   For $n\ge7$, against the teacher who picks a key with probability proportional to its surplus $d$, the unique optimal strategy answers false exactly at questions $2$ and $n-3$ (the paper's third and $(n-2)$-nd) and true elsewhere. Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Corollary 5.2

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem proportional_optimal (n : ℕ) (hn : 7 ≤ n) :
    IsUniqueOptimal (fun d => (d : ℝ)) n (pattern n) := by sorry

end Miyadera2026
