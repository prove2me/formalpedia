-- Prove2me | Theorems.hex_a0.hex_34.Thm_WheelFanChebyshevSNFCore_t13_fan_dist_pronic_values
-- name    : WheelFanChebyshevSNFCore.t13_fan_dist_pronic_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:27:44.015491+00:00
-- url     : https://prove2.me/theorems/a034b95e-8ed8-566d-b931-2bae1d2d6e94
-- title:
--   T13 fan dist pronic values (ARR-2026-1TETTAZM3T90TVDN)
-- statement:
--   Formalized theorem `WheelFanChebyshevSNFCore.t13_fan_dist_pronic_values` from **Complete Four-Operator Integral Smith Normal Forms of Wheel Graphs W_n = K_1 v C_n and Fan Graphs F_n = K_1 v P_n: Fibonacci-Lucas Alternation, Unitary Critical Groups, and Diameter-2 Parity Laws** (`ARR-2026-1TETTAZM3T90TVDN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WheelFanChebyshevSNFCore.lean` (`ARR-2026-1TETTAZM3T90TVDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Wheel Graphs W_n = K_1 v C_n and Fan Graphs F_n = K_1 v P_n: Fibonacci-Lucas Alternation, Unitary Critical", AIRR.SCIENCE record ARR-2026-1TETTAZM3T90TVDN, https://airr.science/papers/ARR-2026-1TETTAZM3T90TVDN/ â€” src/lean/WheelFanChebyshevSNFCore.lean#L64-L69

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem WheelFanChebyshevSNFCore.t13_fan_dist_pronic_values :
    (4 / 2) * (4 / 2 + 1) = 6 ∧
    (6 / 2) * (6 / 2 + 1) = 12 ∧
    (8 / 2) * (8 / 2 + 1) = 20 ∧
    (10 / 2) * (10 / 2 + 1) = 30 ∧
    (12 / 2) * (12 / 2 + 1) = 42 := by sorry
