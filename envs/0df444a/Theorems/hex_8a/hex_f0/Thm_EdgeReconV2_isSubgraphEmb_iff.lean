-- Prove2me | Theorems.hex_8a.hex_f0.Thm_EdgeReconV2_isSubgraphEmb_iff
-- name    : EdgeReconV2.isSubgraphEmb_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:24:43.758393+00:00
-- url     : https://prove2.me/theorems/8af0d995-49f7-5935-8e02-c88b787fbaa9
-- title:
--   Is Subgraph Emb iff (ARR-2026-01PYB3Q92196PV85)
-- statement:
--   Formalized theorem `EdgeReconV2.isSubgraphEmb_iff` from **Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valuation** (`ARR-2026-01PYB3Q92196PV85`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EdgeReconV2.lean` (`ARR-2026-01PYB3Q92196PV85`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valua", AIRR.SCIENCE record ARR-2026-01PYB3Q92196PV85, https://airr.science/papers/ARR-2026-01PYB3Q92196PV85/ (DOI: 10.5281/zenodo.24646463) — src/lean/EdgeReconV2.lean#L597-L612

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem EdgeReconV2.isSubgraphEmb_iff {n : Nat} (F G : SimpleGraph n) (π : Perm n) :
    IsSubgraphEmb F G π = true ↔
    ∀ u v : Fin n, F.adj u v = true → G.adj (π.fwd u) (π.fwd v) = true := by sorry
