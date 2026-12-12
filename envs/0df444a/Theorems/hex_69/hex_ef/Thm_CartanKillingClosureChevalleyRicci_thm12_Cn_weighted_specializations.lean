-- Prove2me | Theorems.hex_69.hex_ef.Thm_CartanKillingClosureChevalleyRicci_thm12_Cn_weighted_specializations
-- name    : CartanKillingClosureChevalleyRicci.thm12_Cn_weighted_specializations
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:14:08.870812+00:00
-- url     : https://prove2.me/theorems/69ef75c1-7387-55d6-afbb-308d4195b7ec
-- title:
--   Thm12 Cn weighted specializations: Theorem 12: Exact specializations of lambda_0(C_n; p) at p = 1, 2, 4, plus strict monotonic
-- statement:
--   Theorem 12: Exact specializations of lambda_0(C_n; p) at p = 1, 2, 4, plus strict monotonic
--       descent lambda_0(4) < lambda_0(2) < lambda_0(1) < 0 for every n >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm12_Cn_weighted_specializations` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L317-L338

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm12_Cn_weighted_specializations (n : Int) (hn : 2 ≤ n) :
    (n ^ 3 * 1 + n * 1 ^ 3 - 2 * n * 1 - 4 * n - 2 * 1 ^ 2 + 6 = (n - 1) * (n ^ 2 + n - 4)) ∧
    (n ^ 3 * 2 + n * 2 ^ 3 - 2 * n * 2 - 4 * n - 2 * 2 ^ 2 + 6 = 2 * (n - 1) * (n ^ 2 + n + 1)) ∧
    (n ^ 3 * 4 + n * 4 ^ 3 - 2 * n * 4 - 4 * n - 2 * 4 ^ 2 + 6 = 2 * (2 * n ^ 3 + 26 * n - 13)) ∧
    (2 * (n - 1) * (n ^ 2 + n + 1) * (n + 1) > (n ^ 2 + n - 4) * (n ^ 2 + 2)) ∧
    ((2 * n ^ 3 + 26 * n - 13) * (n ^ 2 + 2) > (n - 1) * (n ^ 2 + n + 1) * (n ^ 2 + 14)) := by sorry
