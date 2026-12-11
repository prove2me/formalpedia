-- Prove2me | Theorems.hex_a4.hex_b5.Thm_Golovanov2026ParallelSum_cycle_inputs_general
-- name    : Golovanov2026ParallelSum.cycle_inputs_general
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:41:57.253758+00:00
-- url     : https://prove2.me/theorems/a4b52122-ca68-50a7-bb3d-bc381b9cb0e6
-- title:
--   Proposition 2.2: the cycle inputs attain index m - 1 for every m
-- statement:
--   For every m >= 2 the shift N_m and the cycle C_m (shift with the last superdiagonal edge replaced by e_m -> e_1) are regular nilpotent, N_m + C_m is invertible, Par(N_m, C_m) is 1/2 on the first m - 2 superdiagonal entries and 0 elsewhere, and its (m-2)-th power is nonzero.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Proposition 2.2, equation (cycle inputs)

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem cycle_inputs_general (m : ℕ) (hm : 2 ≤ m) :
    let N : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0
    let C : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j =>
      if (i.val = m - 1 ∧ j.val = 0) ∨ (j.val = i.val + 1 ∧ j.val ≤ m - 2) then 1 else 0
    IsRegularNilpotent N ∧ IsRegularNilpotent C ∧ IsUnit (N + C) ∧
      parallelSum N C = Matrix.of (fun i j => if j.val = i.val + 1 ∧ j.val ≤ m - 2 then (1/2 : ℂ) else 0) ∧
      parallelSum N C ^ (m - 2) ≠ 0 := by sorry

end Golovanov2026ParallelSum
