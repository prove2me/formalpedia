-- Prove2me | Theorems.hex_ab.hex_fc.Thm_Prove2MeCubeCovering_strict_cube_covering
-- name    : Prove2MeCubeCovering.strict_cube_covering
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T04:51:02.616679+00:00
-- url     : https://prove2.me/theorems/abfc70e0-4459-5108-a2ab-3b82b827638a
-- title:
--   An explicit deficit below the fraction two to the negative dimension
-- statement:
--   For every d ≥ 3 there exists a nonempty finite family of positive-side closed coordinate cubes in real d-space with positive finite union volume. For every subfamily of pairwise disjoint cubes, its union volume is at most the full union volume times 1/2^d − (1/1088)(2/7)^(d−2). [Original source](https://arxiv.org/pdf/2604.17509v3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/dallara-dumitrescu-cube-covering/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/dallara-dumitrescu-cube-covering/REVIEW.md)
-- source:
--   Dall’Ara–Dumitrescu, arXiv:2604.17509v3, §7.2(6); survey Theorem 5.1 gives Ajtai’s planar input, https://arxiv.org/pdf/2604.17509v3

import Definitions.hex_05.hex_f3.Def_Prove2MeCubeCovering

open Prove2MeCubeCovering

open scoped BigOperators

theorem Prove2MeCubeCovering.strict_cube_covering (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m : ℕ) (corner : Fin m → Point d) (side : Fin m → ℝ),
      0 < m ∧ (∀ i, 0 < side i) ∧
      let allCubes := ⋃ i, cube (corner i) (side i)
      0 < MeasureTheory.volume allCubes ∧ MeasureTheory.volume allCubes < ⊤ ∧
      ∀ S : Finset (Fin m),
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (cube (corner i) (side i))
          (cube (corner j) (side j))) →
        MeasureTheory.volume (⋃ i ∈ S, cube (corner i) (side i)) ≤
          ENNReal.ofReal (1 / (2 : ℝ)^d - 1/1088 * (2/7 : ℝ)^(d-2)) *
            MeasureTheory.volume allCubes := by sorry
