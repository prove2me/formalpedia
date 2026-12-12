-- Prove2me | Theorems.hex_55.hex_58.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_delsarte_benchmark_dual_feasibility_cert
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.delsarte_benchmark_dual_feasibility_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:14:07.247579+00:00
-- url     : https://prove2.me/theorems/5558e61f-b4fd-5ef8-8d21-5c95666eb3f9
-- title:
--   Delsarte benchmark dual feasibility cert: Theorem 20 (EXACT DELSARTE KRAWTCHOUK & EBERLEIN DUAL-FEASIBILITY BENCHMARK CERTIFICATES):
-- statement:
--   Theorem 20 (EXACT DELSARTE KRAWTCHOUK & EBERLEIN DUAL-FEASIBILITY BENCHMARK CERTIFICATES):
--       Certifies directly inside the Lean 4.36.0 kernel:
--       (1) `Comb LP == Delsarte LP` (`ahat_1 = ahat_2 = 0`, `ahat_k >= 0` for `3 <= k <= m`) on
--           `H(4,2), H(6,2), H(8,2), H(6,3), H(9,3), H(8,4)`, ternary non-multiples `H(5,3), H(8,3)`,
--           and odd binary `H(4s+3, 2)` at `H(7,2), H(11,2)`;
--       (2) Exact punctured-Hadamard Delsarte primal+dual optimality (`B^*_Del = 4s+4 > 4s+2 = B^*_Comb`)
--           on `H(5,2), H(9,2), H(13,2)` (`s = 1, 2, 3`);
--       (3) `Comb LP == Delsarte LP` via exact cleared Eberlein dual vectors on balanced Johnson
--           `J(6,3), J(8,4), J(10,5), J(12,6)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.delsarte_benchmark_dual_feasibility_cert` from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L3143-L3170

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.delsarte_benchmark_dual_feasibility_cert :
    checkHammingDelsarteFeas 4 2 [1, 0, 3, 2, 0] = true ∧
    checkHammingDelsarteFeas 6 2 [1, 0, 0, 4, 3, 0, 0] = true ∧
    checkHammingDelsarteFeas 8 2 [1, 0, 0, 0, 5, 4, 0, 0, 0] = true ∧
    checkHammingDelsarteFeas 6 3 [1, 0, 0, 0, 10, 4, 0] = true ∧
    checkHammingDelsarteFeas 9 3 [1, 0, 0, 0, 0, 0, 14, 6, 0, 0] = true ∧
    checkHammingDelsarteFeas 8 4 [1, 0, 0, 0, 0, 0, 21, 6, 0] = true ∧
    checkHammingDelsarteFeas 5 3 [2, 0, 0, 10, 15, 0] = true ∧
    checkHammingDelsarteFeas 8 3 [7, 0, 0, 0, 0, 48, 80, 0, 0] = true ∧
    checkHammingDelsarteFeas 7 2 [1, 0, 0, 0, 7, 0, 0, 0] = true ∧
    checkHammingDelsarteFeas 11 2 [1, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0] = true ∧
    checkH4s1DelsarteOpt 1 = true ∧
    checkH4s1DelsarteOpt 2 = true ∧
    checkH4s1DelsarteOpt 3 = true ∧
    checkJohnsonDelsarteFeas 6 3 [1, 3, 6, 0] = true ∧
    checkJohnsonDelsarteFeas 8 4 [2, 0, 15, 4, 0] = true ∧
    checkJohnsonDelsarteFeas 10 5 [4, 0, 15, 35, 0, 0] = true ∧
    checkJohnsonDelsarteFeas 12 6 [3, 0, 0, 32, 9, 0, 0] = true := by sorry
