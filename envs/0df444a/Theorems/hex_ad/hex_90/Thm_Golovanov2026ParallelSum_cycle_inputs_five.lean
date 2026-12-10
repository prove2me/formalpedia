-- Prove2me | Theorems.hex_ad.hex_90.Thm_Golovanov2026ParallelSum_cycle_inputs_five
-- name    : Golovanov2026ParallelSum.cycle_inputs_five
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:45:16.700397+00:00
-- url     : https://prove2.me/theorems/ad90184d-c1ee-5aed-973e-4fdd5b1cffa2
-- title:
--   Proposition 2.2 at m = 5: the cycle inputs
-- statement:
--   For m = 5 the shift and the cycle inputs are regular nilpotent, det(N_5 + C_5) = 8, Par(N_5, C_5) = (E_12 + E_23 + E_34)/2, and its third power is nonzero while its fourth power is 0.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Proposition 2.2, equation (cycle inputs), m = 5

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem cycle_inputs_five :
    let N5 : Matrix (Fin 5) (Fin 5) ℚ := !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0]
    let C5 : Matrix (Fin 5) (Fin 5) ℚ := !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0]
    IsRegularNilpotent N5 ∧ IsRegularNilpotent C5 ∧ (N5 + C5).det = 8 ∧
      parallelSum N5 C5 = !![0, 1/2, 0, 0, 0; 0, 0, 1/2, 0, 0; 0, 0, 0, 1/2, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0] ∧
      (parallelSum N5 C5) ^ 3 ≠ 0 ∧ (parallelSum N5 C5) ^ 4 = 0 := by sorry

end Golovanov2026ParallelSum
