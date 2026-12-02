-- Prove2me | Theorems.hex_bc.hex_c0.Thm_Miyadera2026_small_ties
-- name    : Miyadera2026.small_ties
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:33:08.418347+00:00
-- url     : https://prove2.me/theorems/bcc06b1d-3440-543a-bca5-62062272bdc6
-- title:
--   Remark 5.3: ties for n = 4 and n = 6
-- statement:
--   $W_1(4)=W_2(4)=W_2(6)=W_3(6)=0$ and $D_1(4)=D_2(4)=D_2(6)=D_3(6)=0$. Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Remark 5.3

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem small_ties :
    W 4 1 = 0 ∧ W 4 2 = 0 ∧ W 6 2 = 0 ∧ W 6 3 = 0 ∧
    D 4 1 = 0 ∧ D 4 2 = 0 ∧ D 6 2 = 0 ∧ D 6 3 = 0 := by sorry

end Miyadera2026
