-- Prove2me | Theorems.hex_9b.hex_a7.Thm_CartanKillingClosureChevalleyRicci_thm01_Cn_Qp_matrix_sylvester
-- name    : CartanKillingClosureChevalleyRicci.thm01_Cn_Qp_matrix_sylvester
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:03:27.75909+00:00
-- url     : https://prove2.me/theorems/9ba7422c-7dfe-5334-a5ca-1f9c50702aa1
-- title:
--   Thm01 Cn Qp matrix sylvester: Theorem 1: Symmetry and exact positivity of all three Sylvester leading principal
-- statement:
--   Theorem 1: Symmetry and exact positivity of all three Sylvester leading principal
--       minors computed directly from the 3x3 matrix `mat_Cn_Qp n` for all n >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm01_Cn_Qp_matrix_sylvester` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L84-L117

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm01_Cn_Qp_matrix_sylvester (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let D := n * (n - 1) * (n + 1)
    let M := mat_Cn_Qp n
    M.a12 = M.a21 ∧ M.a13 = M.a31 ∧ M.a23 = M.a32 ∧
    0 < D ∧
    M.minor1 = 3 * ((((4 * m + 47) * m + 201) * m + 368) * m + 241) ∧
    M.minor2 = 3 * D * (((((88 * m + 1182) * m + 6137) * m + 15299) * m + 18180) * m + 8158) ∧
    M.minor3 = 36 * D * D * (((((((88 * m + 1478) * m + 10427) * m + 40090) * m + 90539) * m
        + 119599) * m + 85072) * m + 24959) ∧
    0 < M.minor1 ∧ 0 < M.minor2 ∧ 0 < M.minor3 := by sorry
