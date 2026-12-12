-- Prove2me | Theorems.hex_7d.hex_3d.Thm_EdgeReconV2_mem_allPairs
-- name    : EdgeReconV2.mem_allPairs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:23:16.972836+00:00
-- url     : https://prove2.me/theorems/7d3d9bae-acf2-5b93-b48e-a58ed79019b6
-- title:
--   Mem all Pairs: Membership characterization for `allPairs n`
-- statement:
--   Membership characterization for `allPairs n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EdgeReconV2.mem_allPairs` from `src/lean/EdgeReconV2.lean` (`ARR-2026-01PYB3Q92196PV85`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valua", AIRR.SCIENCE record ARR-2026-01PYB3Q92196PV85, https://airr.science/papers/ARR-2026-01PYB3Q92196PV85/ (DOI: 10.5281/zenodo.24646463) — src/lean/EdgeReconV2.lean#L96-L109

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem EdgeReconV2.mem_allPairs {n : Nat} (e : Fin n × Fin n) :
    e ∈ allPairs n ↔ e.1.val < e.2.val := by sorry
