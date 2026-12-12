-- Prove2me | Theorems.hex_b2.hex_27.Thm_CartanKillingClosureChevalleyRicci_thm18_F4_chevalley_ray_unique_threshold
-- name    : CartanKillingClosureChevalleyRicci.thm18_F4_chevalley_ray_unique_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:16:19.148208+00:00
-- url     : https://prove2.me/theorems/b2276afe-bb86-54e1-914a-d20481d9de57
-- title:
--   Thm18 F4 chevalley ray unique threshold: Theorem 18: Exact linear Chevalley ray t in [0, 1] for F_4 (lambda = 1 + 3t, N^2 in {1, 4}):
-- statement:
--   Theorem 18: Exact linear Chevalley ray t in [0, 1] for F_4 (lambda = 1 + 3t, N^2 in {1, 4}):
--       P_{F_4}(t) = 2833380 t^4 + 2491965 t^3 + 850275 t^2 - 496452 t - 827072 is STRICTLY CONVEX
--       on [0, oo) (second derivative P''_{F_4}(a/b) > 0 for all a >= 0, b > 0) with P_{F_4}(0) < 0,
--       proving UNCONDITIONAL UNIQUENESS of t_c(F_4) in (0.584205, 0.584206)
--       (equivalently lambda_c(F_4) = 1 + 3 t_c(F_4) in (2.752616, 2.752617)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm18_F4_chevalley_ray_unique_threshold` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L452-L471

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm18_F4_chevalley_ray_unique_threshold (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) :
    -- Cleared second derivative b^2 * P''_{F_4}(a/b) > 0 for all a >= 0, b > 0:
    let ddp := 34000560 * (a ^ 2) + 14951790 * (a * b) + 1700550 * (b ^ 2)
    0 < ddp ∧
    (let q (u v : Int) := 2833380 * u ^ 4 + 2491965 * u ^ 3 * v + 850275 * u ^ 2 * v ^ 2
        - 496452 * u * v ^ 3 - 827072 * v ^ 4
     q 0 1 < 0 ∧ q 584205 1000000 < 0 ∧ q 584206 1000000 > 0 ∧ q 1 1 > 0) ∧
    (let ql (u v : Int) := 34980 * u ^ 4 - 47625 * u ^ 3 * v + 27470 * u ^ 2 * v ^ 2
        - 217469 * u * v ^ 3 - 624428 * v ^ 4
     ql 2752616 1000000 < 0 ∧ ql 2752617 1000000 > 0) := by sorry
