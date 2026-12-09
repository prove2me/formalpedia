-- Prove2me | Theorems.hex_8a.hex_f7.Thm_IntegralResistanceCore_three_mul_sumConsecProd
-- name    : IntegralResistanceCore.three_mul_sumConsecProd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:10:41.783901+00:00
-- url     : https://prove2.me/theorems/8af7b3db-a6f3-5a0d-9d85-2e06691767d5
-- title:
--   Three mul sum Consec Prod (ARR-2026-345T4SPZAQ8ECBJF)
-- statement:
--   Formalized theorem `IntegralResistanceCore.three_mul_sumConsecProd` from **Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy, and Block-Cut Resistance Invariance** (`ARR-2026-345T4SPZAQ8ECBJF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IntegralResistanceMatrixCore.lean` (`ARR-2026-345T4SPZAQ8ECBJF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy", AIRR.SCIENCE record ARR-2026-345T4SPZAQ8ECBJF, https://airr.science/papers/ARR-2026-345T4SPZAQ8ECBJF/ â€” src/lean/IntegralResistanceMatrixCore.lean#L56-L68

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem IntegralResistanceCore.three_mul_sumConsecProd (m : Nat) :
    3 * sumConsecProd m = m * (m + 1) * (m + 2) := by sorry
