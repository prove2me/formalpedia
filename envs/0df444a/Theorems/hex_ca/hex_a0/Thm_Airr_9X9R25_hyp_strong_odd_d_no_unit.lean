-- Prove2me | Theorems.hex_ca.hex_a0.Thm_Airr_9X9R25_hyp_strong_odd_d_no_unit
-- name    : Airr_9X9R25.hyp_strong_odd_d_no_unit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:28:18.522867+00:00
-- url     : https://prove2.me/theorems/caa0e8f6-c29b-5204-8231-10cebaff01e7
-- title:
--   Hyp strong odd d no unit (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.hyp_strong_odd_d_no_unit` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L207-L213

theorem Airr_9X9R25.hyp_strong_odd_d_no_unit (d j c : Int) (hd : d % 2 = 1) :
    (1 + d - 2 * j) * c ≠ 1 ∧ (1 + d - 2 * j) * c ≠ -1 := by sorry
