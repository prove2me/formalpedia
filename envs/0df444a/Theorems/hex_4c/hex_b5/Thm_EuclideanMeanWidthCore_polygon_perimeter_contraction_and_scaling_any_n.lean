-- Prove2me | Theorems.hex_4c.hex_b5.Thm_EuclideanMeanWidthCore_polygon_perimeter_contraction_and_scaling_any_n
-- name    : EuclideanMeanWidthCore.polygon_perimeter_contraction_and_scaling_any_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:54:16.900978+00:00
-- url     : https://prove2.me/theorems/4cb54533-8844-5cd6-8e25-6edf6189295b
-- title:
--   Polygon perimeter contraction and scaling any n: Theorem 4 (Universal Arbitrary-n Finite-Sum Edge-Length Monotonicity & Scaling Linearity):
-- statement:
--   Theorem 4 (Universal Arbitrary-n Finite-Sum Edge-Length Monotonicity & Scaling Linearity):
--       For EVERY n in Nat, ANY integer sequences l, l' : Fin n -> Int with l'_i <= l_i for all i,
--       and ANY integer scale c:
--         sum_i l'_i <= sum_i l_i   and   sum_i (c * l_i) = c * sum_i l_i.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EuclideanMeanWidthCore.polygon_perimeter_contraction_and_scaling_any_n` from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L447-L455

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.polygon_perimeter_contraction_and_scaling_any_n (n : Nat) (l l' : Fin n → Int) (c : Int)
    (hcontract : ∀ i, l' i ≤ l i) :
    (sumInt n l' ≤ sumInt n l) ∧
    (sumInt n (fun i => c * l i) = c * sumInt n l) := by sorry
