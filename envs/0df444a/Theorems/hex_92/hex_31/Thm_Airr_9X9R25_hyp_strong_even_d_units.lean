-- Prove2me | Theorems.hex_92.hex_31.Thm_Airr_9X9R25_hyp_strong_even_d_units
-- name    : Airr_9X9R25.hyp_strong_even_d_units
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:28:24.655102+00:00
-- url     : https://prove2.me/theorems/92314b8a-b3ae-54ff-b14f-0cde814fadf1
-- title:
--   Hyp strong even d units (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.hyp_strong_even_d_units` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L215-L217

theorem Airr_9X9R25.hyp_strong_even_d_units (k j : Int) :
    (1 + 2 * k - 2 * j = 1 ↔ j = k) ∧ (1 + 2 * k - 2 * j = -1 ↔ j = k + 1) := by sorry
