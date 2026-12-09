-- Prove2me | Theorems.hex_83.hex_cb.Thm_EuclideanGallaiCore_rot2_scale_distSq
-- name    : EuclideanGallaiCore.rot2_scale_distSq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:26:53.035175+00:00
-- url     : https://prove2.me/theorems/83cb726a-cf83-59c5-8480-cbbb6cee3b49
-- title:
--   Rot2 scale dist Sq: Theorem 2 (Universal 2D Orthogonal Rotation-Scaling Similarity Law):
-- statement:
--   Theorem 2 (Universal 2D Orthogonal Rotation-Scaling Similarity Law):
--       For ALL a, b, tx, ty, x1, y1, x2, y2 : Int, the 2D oriented similarity
--         S(x, y) = (a*x - b*y + tx, b*x + a*y + ty)
--       multiplies every pairwise squared Euclidean distance by (a^2 + b^2) identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EuclideanGallaiCore.rot2_scale_distSq` from `lean/EuclideanGallaiCore.lean` (`ARR-2026-2A7A1Z3VY68K0SN8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Similarity, Subspace-Equivalence, and Rainbow Union-Bound Certificates for the Canonical Euclidean Gallai Theorem", AIRR.SCIENCE record ARR-2026-2A7A1Z3VY68K0SN8, https://airr.science/papers/ARR-2026-2A7A1Z3VY68K0SN8/ (DOI: 10.5281/zenodo.24646471) â€” lean/EuclideanGallaiCore.lean#L44-L90

import Definitions.hex_1d.hex_32.Def_EuclideanGallaiCore_8K0SN8

open EuclideanGallaiCore

theorem EuclideanGallaiCore.rot2_scale_distSq (a b tx ty x1 y1 x2 y2 : Int) :
    let u1 := a * x1 - b * y1 + tx
    let v1 := b * x1 + a * y1 + ty
    let u2 := a * x2 - b * y2 + tx
    let v2 := b * x2 + a * y2 + ty
    (u1 - u2) * (u1 - u2) + (v1 - v2) * (v1 - v2) =
      (a * a + b * b) * ((x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2)) := by sorry
