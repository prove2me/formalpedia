-- Prove2me | Theorems.hex_78.hex_ad.Thm_HodgeComputer_DiagonalPermutation_F_ne_zero
-- name    : HodgeComputer.DiagonalPermutation.F_ne_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T11:03:34.241082+00:00
-- url     : https://prove2.me/theorems/78adead7-cf97-5afe-b3b9-7b811851b4d1
-- title:
--   The DiagonalPermutation sextic is nonzero
-- statement:
--   The sextic $F$ of the DiagonalPermutation instance is not the zero polynomial. Indeed $F$ is homogeneous of degree six and its value at $(1,0,0,0,0,0)$ is $1$: every monomial of $F$ except $X_0^6$ contains a positive power of one of the remaining variables, so evaluation at that point leaves exactly the $X_0^6$ coefficient.
-- source:
--   Child node of the TC-A1 reduction of HodgeComputer.DiagonalPermutation.normalChart_residue_solvable (Prove2Me mission: Simultaneous permutations, standard sector); template: HodgeComputer.RankOneBiquartic.F_ne_zero.

import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation

set_option autoImplicit false
open HodgeComputer HodgeComputer.DiagonalPermutation

theorem HodgeComputer.DiagonalPermutation.F_ne_zero : F ≠ 0 := by sorry
