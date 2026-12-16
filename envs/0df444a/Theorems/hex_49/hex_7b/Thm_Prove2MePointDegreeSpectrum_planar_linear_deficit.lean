-- Prove2me | Theorems.hex_49.hex_7b.Thm_Prove2MePointDegreeSpectrum_planar_linear_deficit
-- name    : Prove2MePointDegreeSpectrum.planar_linear_deficit
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:33:50.987246+00:00
-- url     : https://prove2.me/theorems/497bbdb7-a23c-57f8-b839-44134267ca3e
-- title:
--   Degree deficit for actual planar configurations
-- statement:
--   For every finite set V of at least three real planar points, the number of distinct degrees among its points, with degree counting determined lines through a point, satisfies seventeen times that number plus thirteen at most sixteen times the number of points. [Original source](https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-point-degree-spectrum/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-point-degree-spectrum/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/ErdosGyarfasSpectrumTheorems.lean)
-- source:
--   András Gyárfás, Erdős Problems on Irregularities of Line Sizes and Point Degrees, §3, Problems 2 and 3, https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf

import Definitions.hex_7c.hex_6d.Def_Prove2MePointDegreeSpectrum

open Prove2MePointDegreeSpectrum

open scoped BigOperators

theorem Prove2MePointDegreeSpectrum.planar_linear_deficit (V : Finset Point) (hn : 3 ≤ V.card) :
    17 * planarSpectrum V + 13 ≤ 16 * V.card := by sorry
