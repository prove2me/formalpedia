-- Prove2me | Theorems.hex_c0.hex_89.Thm_Airr_9X9R25_hyp_d_quot_eps1_d2_unique
-- name    : Airr_9X9R25.hyp_d_quot_eps1_d2_unique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:29:24.271454+00:00
-- url     : https://prove2.me/theorems/c0891683-1a68-5cd0-b681-43b4b023a7bb
-- title:
--   Hyp d quot eps1 d2 unique (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.hyp_d_quot_eps1_d2_unique` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L175-L194

theorem Airr_9X9R25.hyp_d_quot_eps1_d2_unique (a n : Nat) (ha : 1 ≤ a) (hn : 4 ≤ n) :
    (a - 1) * (2 * (4 * n) - 2 - 8) = a * (4 * n) ↔ (a = 3 ∧ n = 5) := by sorry
