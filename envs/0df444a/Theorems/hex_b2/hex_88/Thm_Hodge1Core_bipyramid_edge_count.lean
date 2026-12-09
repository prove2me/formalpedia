-- Prove2me | Theorems.hex_b2.hex_88.Thm_Hodge1Core_bipyramid_edge_count
-- name    : Hodge1Core.bipyramid_edge_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:17:21.615163+00:00
-- url     : https://prove2.me/theorems/b288441d-b3a8-5c78-830a-4ab52c25a244
-- title:
--   Bipyramid edge count (ARR-2026-1VRRAEAPB395RVFB)
-- statement:
--   Formalized theorem `Hodge1Core.bipyramid_edge_count` from **Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, and Exact Fibonacci-Lucas Wheel and O_{Q(sqrt(3))} Bipyramid Laws** (`ARR-2026-1VRRAEAPB395RVFB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Hodge1LaplacianSNFCore.lean` (`ARR-2026-1VRRAEAPB395RVFB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, ", AIRR.SCIENCE record ARR-2026-1VRRAEAPB395RVFB, https://airr.science/papers/ARR-2026-1VRRAEAPB395RVFB/ â€” src/lean/Hodge1LaplacianSNFCore.lean#L221-L223

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem Hodge1Core.bipyramid_edge_count (n : Nat) (hn : 3 ≤ n) :
    n + n + (n - 2) + 2 = 3 * n := by sorry
