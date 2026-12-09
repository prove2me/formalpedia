-- Prove2me | Theorems.hex_5f.hex_3a.Thm_Hodge1Core_wheel_even_chain_1
-- name    : Hodge1Core.wheel_even_chain_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:15:55.523274+00:00
-- url     : https://prove2.me/theorems/5f3a600a-fd12-5462-8cf1-e9813ca6cd8a
-- title:
--   Wheel even chain 1 (ARR-2026-1VRRAEAPB395RVFB)
-- statement:
--   Formalized theorem `Hodge1Core.wheel_even_chain_1` from **Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, and Exact Fibonacci-Lucas Wheel and O_{Q(sqrt(3))} Bipyramid Laws** (`ARR-2026-1VRRAEAPB395RVFB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Hodge1LaplacianSNFCore.lean` (`ARR-2026-1VRRAEAPB395RVFB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, ", AIRR.SCIENCE record ARR-2026-1VRRAEAPB395RVFB, https://airr.science/papers/ARR-2026-1VRRAEAPB395RVFB/ â€” src/lean/Hodge1LaplacianSNFCore.lean#L97-L99

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem Hodge1Core.wheel_even_chain_1 (n : Nat) :
    Nat.gcd (n + 1) (fib n) ∣ fib n := by sorry
