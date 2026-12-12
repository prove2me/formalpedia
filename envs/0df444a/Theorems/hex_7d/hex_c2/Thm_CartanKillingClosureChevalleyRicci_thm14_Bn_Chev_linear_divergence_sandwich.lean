-- Prove2me | Theorems.hex_7d.hex_c2.Thm_CartanKillingClosureChevalleyRicci_thm14_Bn_Chev_linear_divergence_sandwich
-- name    : CartanKillingClosureChevalleyRicci.thm14_Bn_Chev_linear_divergence_sandwich
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:14:51.167291+00:00
-- url     : https://prove2.me/theorems/7dc2183b-684e-5c45-958a-a6ab38f96a53
-- title:
--   Thm14 Bn Chev linear divergence sandwich: Theorem 14: Unbounded linear negative divergence of Chevalley-weighted B_n:
-- statement:
--   Theorem 14: Unbounded linear negative divergence of Chevalley-weighted B_n:
--       for every n >= 4, -n + 5/2 < lambda_min(Q_S^triv(B_n^Chev)) < -n + 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm14_Bn_Chev_linear_divergence_sandwich` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L379-L401

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm14_Bn_Chev_linear_divergence_sandwich (n : Int) (hn : 4 ≤ n) :
    let m := n - 4
    let den := 2720 * n * (17 * n ^ 2 - 32 * n + 14)
    let tr_num := 10 * (4624 * n ^ 4 - 12223 * n ^ 3 + 10432 * n ^ 2 - 1858 * n - 1560)
    let det_num := -(92480 * n ^ 5 - 568412 * n ^ 4
        + 1227826 * n ^ 3 - 1088424 * n ^ 2 + 303874 * n + 34287)
    let p_upper := den * (n - 3) ^ 2 + tr_num * (n - 3) + det_num
    let p_lower := den * (2 * n - 5) ^ 2 + 2 * tr_num * (2 * n - 5) + 4 * det_num
    p_upper < 0 ∧ 0 < p_lower ∧
    -p_upper = (((57018 * m + 692624) * m + 3092716) * m + 6013398) * m + 4288951 ∧
    p_lower = 4 * ((((12342 * m + 141821) * m + 591664) * m + 1050432) * m + 656809) := by sorry
