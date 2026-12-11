-- Prove2me | Theorems.hex_54.hex_d6.Thm_Airr_9X9R25_nat_mul_pred_add
-- name    : Airr_9X9R25.nat_mul_pred_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:27:36.083161+00:00
-- url     : https://prove2.me/theorems/54d64197-65b4-5db7-83f7-d82d052f56f4
-- title:
--   Nat mul pred add (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.nat_mul_pred_add` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L59-L64

theorem Airr_9X9R25.nat_mul_pred_add (a N : Nat) (ha : 1 ≤ a) :
    (a - 1) * N + N = a * N := by sorry
