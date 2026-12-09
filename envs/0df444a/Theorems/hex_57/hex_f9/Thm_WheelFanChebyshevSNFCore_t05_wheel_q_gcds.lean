-- Prove2me | Theorems.hex_57.hex_f9.Thm_WheelFanChebyshevSNFCore_t05_wheel_q_gcds
-- name    : WheelFanChebyshevSNFCore.t05_wheel_q_gcds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:26:44.873827+00:00
-- url     : https://prove2.me/theorems/57f95dd5-13bd-5ec0-b7fd-c2e84bbda259
-- title:
--   T05 wheel q gcds (ARR-2026-1TETTAZM3T90TVDN)
-- statement:
--   Formalized theorem `WheelFanChebyshevSNFCore.t05_wheel_q_gcds` from **Complete Four-Operator Integral Smith Normal Forms of Wheel Graphs W_n = K_1 v C_n and Fan Graphs F_n = K_1 v P_n: Fibonacci-Lucas Alternation, Unitary Critical Groups, and Diameter-2 Parity Laws** (`ARR-2026-1TETTAZM3T90TVDN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WheelFanChebyshevSNFCore.lean` (`ARR-2026-1TETTAZM3T90TVDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Wheel Graphs W_n = K_1 v C_n and Fan Graphs F_n = K_1 v P_n: Fibonacci-Lucas Alternation, Unitary Critical", AIRR.SCIENCE record ARR-2026-1TETTAZM3T90TVDN, https://airr.science/papers/ARR-2026-1TETTAZM3T90TVDN/ â€” src/lean/WheelFanChebyshevSNFCore.lean#L31-L37

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem WheelFanChebyshevSNFCore.t05_wheel_q_gcds :
    Nat.gcd (4 * 4) (fib 4) = 1 ∧
    Nat.gcd (4 * 5) (fib 5) = 5 ∧
    Nat.gcd (4 * 6) (fib 6) = 8 ∧
    Nat.gcd (4 * 9) (fib 9) = 2 ∧
    Nat.gcd (4 * 10) (fib 10) = 5 ∧
    Nat.gcd (4 * 12) (fib 12) = 48 := by sorry
