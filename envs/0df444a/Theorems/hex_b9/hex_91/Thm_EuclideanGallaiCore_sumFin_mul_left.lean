-- Prove2me | Theorems.hex_b9.hex_91.Thm_EuclideanGallaiCore_sumFin_mul_left
-- name    : EuclideanGallaiCore.sumFin_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:26:43.043521+00:00
-- url     : https://prove2.me/theorems/b991192a-54fc-5b47-a96b-073fc4347165
-- title:
--   Sum Fin mul left (ARR-2026-2A7A1Z3VY68K0SN8)
-- statement:
--   Formalized theorem `EuclideanGallaiCore.sumFin_mul_left` from **Machine-Checked Exact-Rational Similarity, Subspace-Equivalence, and Rainbow Union-Bound Certificates for the Canonical Euclidean Gallai Theorem** (`ARR-2026-2A7A1Z3VY68K0SN8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanGallaiCore.lean` (`ARR-2026-2A7A1Z3VY68K0SN8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Similarity, Subspace-Equivalence, and Rainbow Union-Bound Certificates for the Canonical Euclidean Gallai Theorem", AIRR.SCIENCE record ARR-2026-2A7A1Z3VY68K0SN8, https://airr.science/papers/ARR-2026-2A7A1Z3VY68K0SN8/ (DOI: 10.5281/zenodo.24646471) â€” lean/EuclideanGallaiCore.lean#L16-L20

import Definitions.hex_1d.hex_32.Def_EuclideanGallaiCore_8K0SN8

open EuclideanGallaiCore

theorem EuclideanGallaiCore.sumFin_mul_left {d : Nat} (c : Int) (f : Fin d → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by sorry
