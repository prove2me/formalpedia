-- Prove2me | Theorems.hex_6e.hex_23.Thm_Prove2MeLaplacianDiameter_spectral_count
-- name    : Prove2MeLaplacianDiameter.spectral_count
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T03:34:32.781591+00:00
-- url     : https://prove2.me/theorems/6e239a4f-4be4-57f9-9460-290bc99c88a2
-- title:
--   All admissible orders, diameters, and parameters
-- statement:
--   For a connected simple graph G of order n and diameter d, let 0≤c≤d−2 and max(2,c)≤d≤n−2−c. The number of Laplacian eigenvalues in [n−d+2−c,n], counted with multiplicity, is at most n−d+c. [Original source](https://journals.uwyo.edu/index.php/ela/article/download/8757/6821) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/xu-zhou-laplacian-diameter/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/xu-zhou-laplacian-diameter/PRIORITY.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/XuZhouDiameter.lean)
-- source:
--   Leyou Xu and Bo Zhou, Diameter vs. Laplacian Eigenvalue Distribution, Conjecture 1.1, p. 775, https://journals.uwyo.edu/index.php/ela/article/download/8757/6821

import Definitions.hex_7e.hex_df.Def_Prove2MeLaplacianDiameter

open Prove2MeLaplacianDiameter

open scoped BigOperators

theorem Prove2MeLaplacianDiameter.spectral_count (n d c : ℕ) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (diameter : G.diam = d) (hc : c ≤ d - 2) (hd : max 2 c ≤ d)
    (hn : d ≤ n - 2 - c) :
    countSpectrum G ((n : ℝ) - d + 2 - c) n ≤ n - d + c := by sorry
