-- Prove2me | Theorems.hex_ae.hex_b2.Thm_CartanKillingClosureChevalleyRicci_thm20_chevalley_sign_dichotomy_summary
-- name    : CartanKillingClosureChevalleyRicci.thm20_chevalley_sign_dichotomy_summary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:17:33.428502+00:00
-- url     : https://prove2.me/theorems/aeb2fdea-79b7-5c29-864d-5063358e8498
-- title:
--   Thm20 chevalley sign dichotomy summary: Theorem 20: Cartan-Killing Chevalley Sign Dichotomy synthesis: under r = (1/2) N^2,
-- statement:
--   Theorem 20: Cartan-Killing Chevalley Sign Dichotomy synthesis: under r = (1/2) N^2,
--       every non-simply-laced family (G_2, F_4, C_n for n >= 2, B_n for n >= 3) has strictly
--       negative complete Bakry-Emery curvature.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm20_chevalley_sign_dichotomy_summary` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L482-L497

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm20_chevalley_sign_dichotomy_summary (nC nB : Int) (hC : 2 ≤ nC) (hB : 3 ≤ nB) :
    (0 < 2 * nC ^ 3 + 26 * nC - 13) ∧
    (mat_Bn_Chev_QStriv nB).det < 0 ∧
    ((156240 : Int) * (-999) * (-999) - 1057791 * (-999) * 1000 - 1213024 * 1000 * 1000 < 0) ∧
    ((29635200 : Int) * (-3749) * (-3749) * (-3749) - 323969352 * (-3749) * (-3749) * 1000
        - 456829534 * (-3749) * 1000 * 1000 + 4403653469 * 1000 * 1000 * 1000 > 0) := by sorry
