-- Prove2me | Theorems.hex_d0.hex_b0.Thm_EuclideanMeanWidthCore_euclidean_cs_and_triangle_any_d
-- name    : EuclideanMeanWidthCore.euclidean_cs_and_triangle_any_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:54:11.577122+00:00
-- url     : https://prove2.me/theorems/d0b08437-f567-552d-bc9c-dbcfbe5bd9c3
-- title:
--   Euclidean cs and triangle any d: Theorem 1 (Universal Arbitrary-Dimension Euclidean Cauchy-Schwarz & Radical-Free Triangle Inequality):
-- statement:
--   Theorem 1 (Universal Arbitrary-Dimension Euclidean Cauchy-Schwarz & Radical-Free Triangle Inequality):
--       For EVERY dimension d in Nat and ALL vectors u, v : Fin d -> Int:
--       (i)   Norm-squared scaling: ||c * u||^2 = c^2 * ||u||^2 and translation invariance ||(u+t)-(v+t)||^2 = ||u-v||^2.
--       (ii)  Cauchy-Schwarz: (u . v)^2 <= ||u||^2 * ||v||^2.
--       (iii) Exact radical-free triangle inequality: for all integers ru, rv >= 0 with
--             ||u||^2 <= ru^2 and ||v||^2 <= rv^2, we have ||u + v||^2 <= (ru + rv)^2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EuclideanMeanWidthCore.euclidean_cs_and_triangle_any_d` from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L109-L229

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.euclidean_cs_and_triangle_any_d (d : Nat) (u v t : Fin d → Int) (c : Int) :
    (normSqD d (fun i => c * u i) = (c * c) * normSqD d u) ∧
    (normSqD d (fun i => (u i + t i) - (v i + t i)) = normSqD d (fun i => u i - v i)) ∧
    (dotD d u v * dotD d u v ≤ normSqD d u * normSqD d v) ∧
    (∀ ru rv : Int, 0 ≤ ru → 0 ≤ rv →
      normSqD d u ≤ ru * ru → normSqD d v ≤ rv * rv →
      normSqD d (fun i => u i + v i) ≤ (ru + rv) * (ru + rv)) := by sorry
