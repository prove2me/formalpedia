-- Prove2me | Theorems.hex_7b.hex_66.Thm_EdgeReconV2_sum_map_double
-- name    : EdgeReconV2.sum_map_double
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:23:27.151862+00:00
-- url     : https://prove2.me/theorems/7b66c206-d896-5c7b-bf00-4873ed94e08a
-- title:
--   Sum map double: Helper: double-sum swap over two lists
-- statement:
--   Helper: double-sum swap over two lists.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EdgeReconV2.sum_map_double` from `src/lean/EdgeReconV2.lean` (`ARR-2026-01PYB3Q92196PV85`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valua", AIRR.SCIENCE record ARR-2026-01PYB3Q92196PV85, https://airr.science/papers/ARR-2026-01PYB3Q92196PV85/ (DOI: 10.5281/zenodo.24646463) — src/lean/EdgeReconV2.lean#L984-L1001

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem EdgeReconV2.sum_map_double {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Nat) :
    (L1.map (fun a => (L2.map (fun b => f a b)).sum)).sum =
    (L2.map (fun b => (L1.map (fun a => f a b)).sum)).sum := by sorry
