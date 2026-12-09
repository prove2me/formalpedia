-- Prove2me | Theorems.hex_c9.hex_27.Thm_Hodge1Core_pellQ_mono_odd_pair
-- name    : Hodge1Core.pellQ_mono_odd_pair
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:17:03.455424+00:00
-- url     : https://prove2.me/theorems/c92795b5-42f2-52cb-a8fd-a9f9a544343e
-- title:
--   Pell Q mono odd pair (ARR-2026-1VRRAEAPB395RVFB)
-- statement:
--   Formalized theorem `Hodge1Core.pellQ_mono_odd_pair` from **Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, and Exact Fibonacci-Lucas Wheel and O_{Q(sqrt(3))} Bipyramid Laws** (`ARR-2026-1VRRAEAPB395RVFB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Hodge1LaplacianSNFCore.lean` (`ARR-2026-1VRRAEAPB395RVFB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, ", AIRR.SCIENCE record ARR-2026-1VRRAEAPB395RVFB, https://airr.science/papers/ARR-2026-1VRRAEAPB395RVFB/ â€” src/lean/Hodge1LaplacianSNFCore.lean#L199-L207

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem Hodge1Core.pellQ_mono_odd_pair (n : Nat) :
    pellQ n ≤ pellQ (n + 1) ∧ pellQ n % 2 = 1 ∧ pellQ (n + 1) % 2 = 1 := by sorry
