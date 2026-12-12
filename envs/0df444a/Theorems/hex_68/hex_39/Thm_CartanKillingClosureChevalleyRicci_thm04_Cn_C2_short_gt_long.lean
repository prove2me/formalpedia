-- Prove2me | Theorems.hex_68.hex_39.Thm_CartanKillingClosureChevalleyRicci_thm04_Cn_C2_short_gt_long
-- name    : CartanKillingClosureChevalleyRicci.thm04_Cn_C2_short_gt_long
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:01:33.352628+00:00
-- url     : https://prove2.me/theorems/683919a6-0dcc-55be-b843-93174d9c2a0f
-- title:
--   Thm04 Cn C2 short gt long: Theorem 4: Base case C_2 (n = 2): short-root minimal eigenvalue 1 - sqrt(17)/4 strictly
-- statement:
--   Theorem 4: Base case C_2 (n = 2): short-root minimal eigenvalue 1 - sqrt(17)/4 strictly
--       exceeds -1/12 (13^2 = 169 > 153 = 9*17), and 48 x^2 - 100 x + 39 > 0 at x = -1/12.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm04_Cn_C2_short_gt_long` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L165-L171

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm04_Cn_C2_short_gt_long :
    (13 : Int) * 13 > 9 * 17 ∧
    (48 : Int) * (-1) * (-1) - 100 * (-1) * 12 + 39 * 12 * 12 > 0 ∧
    (100 : Int) > 0 ∧ (39 : Int) > 0 := by sorry
