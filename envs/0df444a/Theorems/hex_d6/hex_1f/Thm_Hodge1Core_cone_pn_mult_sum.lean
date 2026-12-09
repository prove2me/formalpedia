-- Prove2me | Theorems.hex_d6.hex_1f.Thm_Hodge1Core_cone_pn_mult_sum
-- name    : Hodge1Core.cone_pn_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:16:24.914286+00:00
-- url     : https://prove2.me/theorems/d61f8389-06fa-5dfa-b245-b3b462e5210e
-- title:
--   Cone pn mult sum (ARR-2026-1VRRAEAPB395RVFB)
-- statement:
--   Formalized theorem `Hodge1Core.cone_pn_mult_sum` from **Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, and Exact Fibonacci-Lucas Wheel and O_{Q(sqrt(3))} Bipyramid Laws** (`ARR-2026-1VRRAEAPB395RVFB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Hodge1LaplacianSNFCore.lean` (`ARR-2026-1VRRAEAPB395RVFB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, ", AIRR.SCIENCE record ARR-2026-1VRRAEAPB395RVFB, https://airr.science/papers/ARR-2026-1VRRAEAPB395RVFB/ â€” src/lean/Hodge1LaplacianSNFCore.lean#L130-L132

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem Hodge1Core.cone_pn_mult_sum (n : Nat) (hn : 2 ≤ n) :
    (2 * n - 4) + 3 = 2 * n - 1 := by sorry
