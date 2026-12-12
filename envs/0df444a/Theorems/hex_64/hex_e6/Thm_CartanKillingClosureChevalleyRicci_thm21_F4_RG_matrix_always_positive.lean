-- Prove2me | Theorems.hex_64.hex_e6.Thm_CartanKillingClosureChevalleyRicci_thm21_F4_RG_matrix_always_positive
-- name    : CartanKillingClosureChevalleyRicci.thm21_F4_RG_matrix_always_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:17:12.784455+00:00
-- url     : https://prove2.me/theorems/64e67818-1d7b-58b4-9640-5795caaf0e70
-- title:
--   Thm21 F4 RG matrix always positive: Theorem 21: Matrix-level proof for EVERY positive rational g = a/b > 0 (a > 0, b > 0)
-- statement:
--   Theorem 21: Matrix-level proof for EVERY positive rational g = a/b > 0 (a > 0, b > 0)
--       that `mat_F4_RG a b` has strictly positive trace and strictly positive determinant
--       computed directly from its 2x2 matrix entries, proving lambda_min(Q_RG(g)) > 0 for all g > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm21_F4_RG_matrix_always_positive` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L511-L551

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm21_F4_RG_matrix_always_positive (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    let M := mat_F4_RG a b
    let D := (a ^ 2 + 4 * b ^ 2) * (3 * a ^ 2 + 4 * b ^ 2)
    M.tr = 108 * (a ^ 6) + 795 * (a ^ 5 * b) + 1260 * (a ^ 4 * b ^ 2) + 5004 * (a ^ 3 * b ^ 3)
        + 2308 * (a ^ 2 * b ^ 4) + 5760 * (a * b ^ 5) + 592 * (b ^ 6) ∧
    M.det = 12 * D * b * a * (9 * (a ^ 6) + 3474 * (a ^ 5 * b) + 4173 * (a ^ 4 * b ^ 2)
        + 23112 * (a ^ 3 * b ^ 3) + 16580 * (a ^ 2 * b ^ 4) + 27648 * (a * b ^ 5) + 14208 * (b ^ 6)) ∧
    0 < M.tr ∧ 0 < M.det := by sorry
