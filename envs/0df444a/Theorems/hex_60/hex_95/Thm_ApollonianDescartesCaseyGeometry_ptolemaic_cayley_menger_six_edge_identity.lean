-- Prove2me | Theorems.hex_60.hex_95.Thm_ApollonianDescartesCaseyGeometry_ptolemaic_cayley_menger_six_edge_identity
-- name    : ApollonianDescartesCaseyGeometry.ptolemaic_cayley_menger_six_edge_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:11:46.95817+00:00
-- url     : https://prove2.me/theorems/60953de8-ecee-5f24-a423-e8b9248e00fc
-- title:
--   Ptolemaic cayley menger six edge identity: **Theorem 26** (`ptolemaic_cayley_menger_six_edge_identity`):
-- statement:
--   **Theorem 26** (`ptolemaic_cayley_menger_six_edge_identity`):
--       Exact 4-point planar Cayley-Menger determinant vanishing theorem:
--       for ANY four points `(x₁,y₁), (x₂,y₂), (x₃,y₃), (x₄,y₄) ∈ Z^2` with pairwise squared distances
--       `d_{ij} = (x_i - x_j)^2 + (y_i - y_j)^2`, the 5×5 Cayley-Menger determinant `detCM4` vanishes
--       identically (`detCM4 = 0`), certifying the exact 6-edge syzygy of planar quadrilaterals.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.ptolemaic_cayley_menger_six_edge_identity` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L1037-L1051

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.ptolemaic_cayley_menger_six_edge_identity (x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    let d12 := (x1 - x2) ^ 2 + (y1 - y2) ^ 2;
    let d13 := (x1 - x3) ^ 2 + (y1 - y3) ^ 2;
    let d14 := (x1 - x4) ^ 2 + (y1 - y4) ^ 2;
    let d23 := (x2 - x3) ^ 2 + (y2 - y3) ^ 2;
    let d24 := (x2 - x4) ^ 2 + (y2 - y4) ^ 2;
    let d34 := (x3 - x4) ^ 2 + (y3 - y4) ^ 2;
    detCM4 d12 d13 d14 d23 d24 d34 = 0 := by sorry
