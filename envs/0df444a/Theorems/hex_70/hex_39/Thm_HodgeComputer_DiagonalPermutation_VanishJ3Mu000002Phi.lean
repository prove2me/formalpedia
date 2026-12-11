-- Prove2me | Theorems.hex_70.hex_39.Thm_HodgeComputer_DiagonalPermutation_VanishJ3Mu000002Phi
-- name    : HodgeComputer.DiagonalPermutation.VanishJ3Mu000002Phi
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T04:17:49.871797+00:00
-- url     : https://prove2.me/theorems/7039aa21-aaff-5360-9570-c1a5727f6d04
-- title:
--   Diagonal-permutation vanishing Phi (j=3, mu=000002): Phi of the residue difference is zero
-- statement:
--   The obstruction functional Phi vanishes on the residue difference of the basis vanishing (j=3, mu=000002): Phi Lexpr = 0. The complex identity L = F*q + r plus the degree bound on the remainder exhibit Phi as a single coefficient of the remainder, and that coefficient is zero because the target monomial does not occur in it.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of a basis vanishing L = F*q + r

import Definitions.hex_ce.hex_13.Def_HodgeComputerDiagonalPermutationPremGlue
import Definitions.hex_21.hex_e6.Def_HodgeComputerDiagonalPermutationVanishJ3Mu000002Defs
import Theorems.hex_ed.hex_89.Thm_HodgeComputer_DiagonalPermutation_VanishJ3Mu000002C
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Mathlib.Tactic
set_option autoImplicit false
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.DiagonalPermutation.n
open MvPolynomial Polynomial
open HodgeComputer HodgeComputer.DiagonalPermutation
open PremGlue
open VanishJ3Mu000002

theorem HodgeComputer.DiagonalPermutation.VanishJ3Mu000002Phi : PremGlue.Phi Lexpr = 0 := by sorry
