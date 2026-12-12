-- Prove2me | Theorems.hex_78.hex_f3.Thm_EdgeReconV2_isGraphIso_iff
-- name    : EdgeReconV2.isGraphIso_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:25:01.319604+00:00
-- url     : https://prove2.me/theorems/78f3bdbd-60f8-5e0b-835c-83c08b590073
-- title:
--   Is Graph Iso iff (ARR-2026-01PYB3Q92196PV85)
-- statement:
--   Formalized theorem `EdgeReconV2.isGraphIso_iff` from **Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valuation** (`ARR-2026-01PYB3Q92196PV85`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EdgeReconV2.lean` (`ARR-2026-01PYB3Q92196PV85`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valua", AIRR.SCIENCE record ARR-2026-01PYB3Q92196PV85, https://airr.science/papers/ARR-2026-01PYB3Q92196PV85/ (DOI: 10.5281/zenodo.24646463) — src/lean/EdgeReconV2.lean#L618-L637

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem EdgeReconV2.isGraphIso_iff {n : Nat} (G H : SimpleGraph n) (π : Perm n) :
    IsGraphIso G H π = true ↔ ∀ u v : Fin n, G.adj u v = H.adj (π.fwd u) (π.fwd v) := by sorry
