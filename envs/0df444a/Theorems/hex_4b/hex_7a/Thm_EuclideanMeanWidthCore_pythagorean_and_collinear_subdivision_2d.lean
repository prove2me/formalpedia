-- Prove2me | Theorems.hex_4b.hex_7a.Thm_EuclideanMeanWidthCore_pythagorean_and_collinear_subdivision_2d
-- name    : EuclideanMeanWidthCore.pythagorean_and_collinear_subdivision_2d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:52:47.823711+00:00
-- url     : https://prove2.me/theorems/4b7ad87f-5866-5951-813b-ed9e324da382
-- title:
--   Pythagorean and collinear subdivision 2d: Theorem 2 (Euclid's 2D Pythagorean Parametrization & Exact Collinear Copy Insertion):
-- statement:
--   Theorem 2 (Euclid's 2D Pythagorean Parametrization & Exact Collinear Copy Insertion):
--       (i)  For ALL m, n in Int: (m^2 - n^2)^2 + (2mn)^2 = (m^2 + n^2)^2.
--       (ii) For ANY 2D points A = (ax, ay), B = (bx, by) and ANY collinear subdivision
--            Q = ((q - p)*A + p*B) / q (scaled by q > 0 with 0 <= p <= q):
--              ||q*A - Q_scaled||^2 = p^2 * ||B - A||^2,
--              ||Q_scaled - q*B||^2 = (q - p)^2 * ||B - A||^2,
--              and the exact linear length weights satisfy p + (q - p) = q (exact collinear additivity!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EuclideanMeanWidthCore.pythagorean_and_collinear_subdivision_2d` from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L233-L251

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.pythagorean_and_collinear_subdivision_2d
    (m n ax ay bx by_ p q : Int) :
    ((m * m - n * n) * (m * m - n * n) + (2 * m * n) * (2 * m * n) = (m * m + n * n) * (m * m + n * n)) ∧
    (let qx := (q - p) * ax + p * bx
     let qy := (q - p) * ay + p * by_
     let dAB := (bx - ax) * (bx - ax) + (by_ - ay) * (by_ - ay)
     ((qx - q * ax) * (qx - q * ax) + (qy - q * ay) * (qy - q * ay) = (p * p) * dAB) ∧
     ((q * bx - qx) * (q * bx - qx) + (q * by_ - qy) * (q * by_ - qy) = ((q - p) * (q - p)) * dAB) ∧
     (p + (q - p) = q)) := by sorry
