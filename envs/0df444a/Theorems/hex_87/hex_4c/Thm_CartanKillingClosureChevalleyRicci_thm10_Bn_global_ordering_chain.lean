-- Prove2me | Theorems.hex_87.hex_4c.Thm_CartanKillingClosureChevalleyRicci_thm10_Bn_global_ordering_chain
-- name    : CartanKillingClosureChevalleyRicci.thm10_Bn_global_ordering_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:01:50.280229+00:00
-- url     : https://prove2.me/theorems/874c92dd-84b5-5d49-b79a-32439ff643d0
-- title:
--   Thm10 Bn global ordering chain: Theorem 10: Off-diagonal 1x1 minimum kappa_{1x1}(B_n) = (10n-17)/4 strictly exceeds (n-2)/2
-- statement:
--   Theorem 10: Off-diagonal 1x1 minimum kappa_{1x1}(B_n) = (10n-17)/4 strictly exceeds (n-2)/2
--       for every n >= 3, completing the unconditional global lower bound across all blocks of B_n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm10_Bn_global_ordering_chain` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L275-L279

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm10_Bn_global_ordering_chain (n : Int) (hn : 3 ≤ n) :
    10 * n - 17 > 2 * (n - 2) := by sorry
