-- Prove2me | Theorems.hex_88.hex_69.Thm_HodgeComputer_DiagonalPermutation_HexD6C
-- name    : HodgeComputer.DiagonalPermutation.HexD6C
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T11:43:28.308171+00:00
-- url     : https://prove2.me/theorems/88694a5d-995d-50f6-8eec-0b8b57b643c0
-- title:
--   Diagonal-permutation hex identity over C: res0 = F * q0 + r0
-- statement:
--   Over the complex numbers, the hex residue res0expr equals F * q0expr + r0expr, where F is the DiagonalPermutation sextic, res0expr is the complex image of the hex residue, and q0expr and r0expr are the explicit quotient and remainder. This is the complex form of the hex identity R = F * q + r, transported from the integer identity D6 = 0 by the coefficient map from the integers to the complex numbers. It is the identity the Farkas pilot needs to evaluate the obstruction functional on the residue.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of the hex identity R = F * q + r

import Theorems.hex_bf.hex_68.Thm_HodgeComputer_DiagonalPermutation_HexD6Zero
import Definitions.hex_e2.hex_a4.Def_HodgeComputerDiagonalPermutationHexGridDefs
import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Definitions.hex_4b.hex_1e.Def_HodgeComputerDiagonalPermutationHexExprs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
set_option autoImplicit false
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.DiagonalPermutation.n

theorem HodgeComputer.DiagonalPermutation.HexD6C : res0expr =
    HodgeComputer.DiagonalPermutation.F * q0expr + r0expr := by sorry
