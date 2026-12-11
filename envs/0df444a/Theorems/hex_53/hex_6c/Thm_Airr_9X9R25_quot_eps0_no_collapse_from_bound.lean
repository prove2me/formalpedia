-- Prove2me | Theorems.hex_53.hex_6c.Thm_Airr_9X9R25_quot_eps0_no_collapse_from_bound
-- name    : Airr_9X9R25.quot_eps0_no_collapse_from_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:27:47.971129+00:00
-- url     : https://prove2.me/theorems/536cf933-e341-590d-86e3-cccbadc9ae6f
-- title:
--   Quot eps0 no collapse from bound (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.quot_eps0_no_collapse_from_bound` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L95-L108

theorem Airr_9X9R25.quot_eps0_no_collapse_from_bound (a k N : Nat) (ha : 1 ≤ a) (hk : k + 3 ≤ N) :
    2 * (a - 1) * (2 * N - 2 - k) ≠ a * N := by sorry
