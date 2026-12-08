-- Prove2me | Theorems.hex_95.hex_36.Thm_FrontierF135_folded_dist_diam_bound
-- name    : FrontierF135.folded_dist_diam_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:27:20.475744+00:00
-- url     : https://prove2.me/theorems/95364059-88fc-5f18-9463-2586f539f9d3
-- title:
--   Folded dist diam bound: 16. Folded cube distance metric folding bound: min(w, d - w) <= d/2
-- statement:
--   16. Folded cube distance metric folding bound: min(w, d - w) <= d/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF135.folded_dist_diam_bound` from `src/lean/HalvedFoldedCubesSNFCore.lean` (`ARR-2026-5RDX85B6MX8MXRD6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Halved Hypercubes 1/2 Q_d and Folded Hypercubes FQ_d: Exponential Nullity Collapse vs. Closed-Form Walsh-Hadamard Nonsingularity", AIRR.SCIENCE record ARR-2026-5RDX85B6MX8MXRD6, https://airr.science/papers/ARR-2026-5RDX85B6MX8MXRD6/ â€” src/lean/HalvedFoldedCubesSNFCore.lean#L102-L103

theorem FrontierF135.folded_dist_diam_bound (w d : Nat) :
    min w (d - w) ≤ d / 2 := by sorry
