-- Prove2me | Theorems.hex_9f.hex_0e.Thm_EuclideanGallaiCore_colouring_monochromatic_or_bichromatic
-- name    : EuclideanGallaiCore.colouring_monochromatic_or_bichromatic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:27:16.628012+00:00
-- url     : https://prove2.me/theorems/9f0eee2e-3ba8-51b3-8000-e5884eb038e7
-- title:
--   Colouring monochromatic or bichromatic: Theorem 4 (Universal Monochromatic-vs-Rainbow Colouring Dichotomy):
-- statement:
--   Theorem 4 (Universal Monochromatic-vs-Rainbow Colouring Dichotomy):
--       For ANY finite configuration type I and ANY colouring col : I -> C,
--       either all elements share a single colour (monochromatic) OR there exist two
--       distinctly coloured elements (non-monochromatic); moreover, if col is injective,
--       every pair of distinct elements is rainbow (col i != col j)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EuclideanGallaiCore.colouring_monochromatic_or_bichromatic` from `lean/EuclideanGallaiCore.lean` (`ARR-2026-2A7A1Z3VY68K0SN8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Similarity, Subspace-Equivalence, and Rainbow Union-Bound Certificates for the Canonical Euclidean Gallai Theorem", AIRR.SCIENCE record ARR-2026-2A7A1Z3VY68K0SN8, https://airr.science/papers/ARR-2026-2A7A1Z3VY68K0SN8/ (DOI: 10.5281/zenodo.24646471) â€” lean/EuclideanGallaiCore.lean#L117-L137

import Definitions.hex_1d.hex_32.Def_EuclideanGallaiCore_8K0SN8

open EuclideanGallaiCore

theorem EuclideanGallaiCore.colouring_monochromatic_or_bichromatic {I C : Type} (col : I → C) :
    ((∀ i j : I, col i = col j) ∨ (∃ i j : I, col i ≠ col j)) ∧
    ((∀ i j : I, col i = col j → i = j) → ∀ i j : I, i ≠ j → col i ≠ col j) := by sorry
