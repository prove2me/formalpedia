-- Prove2me | Theorems.hex_5f.hex_73.Thm_Golovanov2026ParallelSum_example_nonnilpotent_target
-- name    : Golovanov2026ParallelSum.example_nonnilpotent_target
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:45:03.653416+00:00
-- url     : https://prove2.me/theorems/5f73ae2a-26fe-5036-a02e-dbbb91316dbb
-- title:
--   Example 3.3: nilpotent inputs with a nonnilpotent residue
-- statement:
--   The two explicit rational 4 x 4 matrices N, C are nilpotent (N^3 = -E_21/2, C^3 = -E_12/2, fourth powers 0), det(N + C) = -1/4, and Par(N, C) = diag(0, 0, 1, 1).
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Example 3.3

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem example_nonnilpotent_target :
    let N : Matrix (Fin 4) (Fin 4) ℚ :=
      !![0, 0, 0, 0; 1, 0, -1/6, 2/3; 1, 0, 1/3, 2/3; 1, 0, -1/6, -1/3]
    let C : Matrix (Fin 4) (Fin 4) ℚ :=
      !![0, 1, 2/3, -1/6; 0, 0, 0, 0; 0, 1, -1/3, -1/6; 0, 1, 2/3, 1/3]
    N ^ 4 = 0 ∧ C ^ 4 = 0 ∧ N ^ 3 = -(1/2 : ℚ) • E 1 0 ∧ C ^ 3 = -(1/2 : ℚ) • E 0 1 ∧
      (N + C).det = -1/4 ∧ parallelSum N C = diagonal ![0, 0, 1, 1] := by sorry

end Golovanov2026ParallelSum
