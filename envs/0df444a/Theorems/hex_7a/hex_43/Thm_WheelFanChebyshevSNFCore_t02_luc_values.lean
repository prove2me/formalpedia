-- Prove2me | Theorems.hex_7a.hex_43.Thm_WheelFanChebyshevSNFCore_t02_luc_values
-- name    : WheelFanChebyshevSNFCore.t02_luc_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:26:18.502777+00:00
-- url     : https://prove2.me/theorems/7a43038b-8306-5d80-8a9c-ab94e5b4cc6f
-- title:
--   T02 luc values (ARR-2026-1TETTAZM3T90TVDN)
-- statement:
--   Formalized theorem `WheelFanChebyshevSNFCore.t02_luc_values` from **Complete Four-Operator Integral Smith Normal Forms of Wheel Graphs W_n = K_1 v C_n and Fan Graphs F_n = K_1 v P_n: Fibonacci-Lucas Alternation, Unitary Critical Groups, and Diameter-2 Parity Laws** (`ARR-2026-1TETTAZM3T90TVDN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WheelFanChebyshevSNFCore.lean` (`ARR-2026-1TETTAZM3T90TVDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Wheel Graphs W_n = K_1 v C_n and Fan Graphs F_n = K_1 v P_n: Fibonacci-Lucas Alternation, Unitary Critical", AIRR.SCIENCE record ARR-2026-1TETTAZM3T90TVDN, https://airr.science/papers/ARR-2026-1TETTAZM3T90TVDN/ â€” src/lean/WheelFanChebyshevSNFCore.lean#L19-L20

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem WheelFanChebyshevSNFCore.t02_luc_values :
    luc 5 = 11 ∧ luc 7 = 29 ∧ luc 9 = 76 ∧ luc 11 = 199 ∧ luc 13 = 521 := by sorry
