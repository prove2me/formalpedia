-- Prove2me | Theorems.hex_7e.hex_57.Thm_EdgeReconV2_handshaking_and_high_degree_excess
-- name    : EdgeReconV2.handshaking_and_high_degree_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:24:38.282704+00:00
-- url     : https://prove2.me/theorems/7e57c912-b9c1-553a-8167-f1100d6d4c58
-- title:
--   Handshaking and high degree excess: Theorem 14 (Pillar 4 — Repaired C14 on real `SimpleGraph n`):
-- statement:
--   Theorem 14 (Pillar 4 — Repaired C14 on real `SimpleGraph n`):
--       Exact Handshaking Lemma `∑_v deg_G(v) = 2 * |E(G)|` and high-degree excess bound
--       over `H_{≥ Δ} = {v : deg_G(v) ≥ Δ}`: `∑_{v ∈ H_{≥ Δ}} deg_G(v) + (Δ - 1) * n ≥ 2 * |E(G)|`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EdgeReconV2.handshaking_and_high_degree_excess` from `src/lean/EdgeReconV2.lean` (`ARR-2026-01PYB3Q92196PV85`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valua", AIRR.SCIENCE record ARR-2026-01PYB3Q92196PV85, https://airr.science/papers/ARR-2026-01PYB3Q92196PV85/ (DOI: 10.5281/zenodo.24646463) — src/lean/EdgeReconV2.lean#L1959-L2055

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem EdgeReconV2.handshaking_and_high_degree_excess {n : Nat} (G : SimpleGraph n) (Δ : Nat) (hΔ : 1 ≤ Δ) :
    ((List.finRange n).map (vertexDeg G)).sum = 2 * graphEdgeCount G ∧
    2 * graphEdgeCount G ≤
      (((List.finRange n).filter (fun u => decide (Δ ≤ vertexDeg G u))).map (vertexDeg G)).sum +
      (Δ - 1) * n := by sorry
