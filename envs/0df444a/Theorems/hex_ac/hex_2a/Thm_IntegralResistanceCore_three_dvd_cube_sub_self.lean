-- Prove2me | Theorems.hex_ac.hex_2a.Thm_IntegralResistanceCore_three_dvd_cube_sub_self
-- name    : IntegralResistanceCore.three_dvd_cube_sub_self
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:11:01.623413+00:00
-- url     : https://prove2.me/theorems/ac2a553a-4352-587c-87b9-7ce831153be7
-- title:
--   Three dvd cube sub self: 5. Divisibility by 3 of N*(N^2 - 1) for all N >= 1
-- statement:
--   5. Divisibility by 3 of N*(N^2 - 1) for all N >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntegralResistanceCore.three_dvd_cube_sub_self` from `src/lean/IntegralResistanceMatrixCore.lean` (`ARR-2026-345T4SPZAQ8ECBJF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy", AIRR.SCIENCE record ARR-2026-345T4SPZAQ8ECBJF, https://airr.science/papers/ARR-2026-345T4SPZAQ8ECBJF/ â€” src/lean/IntegralResistanceMatrixCore.lean#L92-L112

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem IntegralResistanceCore.three_dvd_cube_sub_self (N : Nat) (hN : 1 ≤ N) :
    3 ∣ N * (N * N - 1) := by sorry
