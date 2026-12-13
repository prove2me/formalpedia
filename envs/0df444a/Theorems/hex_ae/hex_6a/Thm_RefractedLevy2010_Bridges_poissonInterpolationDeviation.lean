-- Prove2me | Theorems.hex_ae.hex_6a.Thm_RefractedLevy2010_Bridges_poissonInterpolationDeviation
-- name    : RefractedLevy2010.Bridges.poissonInterpolationDeviation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:10:18.402422+00:00
-- url     : https://prove2.me/theorems/ae6a5bc8-7338-5b26-84b8-ca2a7cbd1417
-- title:
--   A Poisson path and grid interpolation differ by at most one cell count
-- statement:
--   Both the actual count and the uncentred interpolation lie between the two cell-end counts; the linear centering is identical.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set
noncomputable section

theorem RefractedLevy2010.Bridges.poissonInterpolationDeviation (N : ℝ → ℝ) (hN : MonotoneOn N (Ici 0)) (u : ℝ) (hu : 0 ≤ u) :
    let k : ℝ := (⌊u⌋₊ : ℕ)
    let s := u-k
    let X := N u-u
    let L := (1-s)*(N k-k)+s*(N (k+1)-(k+1))
    |X-L| ≤ N (k+1)-N k  := by sorry
