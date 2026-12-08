-- Prove2me | Theorems.hex_51.hex_3c.Thm_HodgeComputer_DiagonalPermutation_HexD6RespectsBound
-- name    : HodgeComputer.DiagonalPermutation.HexD6RespectsBound
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T09:54:56.57683+00:00
-- url     : https://prove2.me/theorems/513cfdf1-d496-59cb-8498-3253f57d369c
-- title:
--   Diagonal-permutation hex grid: the packed defect polynomial respects its bounds
-- statement:
--   Let D6 = (Rz - Fz * Qz) - Rzr be the integer defect polynomial of the hex identity R = F * q + r for the DiagonalPermutation Hodge certificate, and let PD6 be its image under the 6-to-3 exponent packing. This theorem states that PD6 respects the bounds (46, 59) with witness (104, 91, 117, MD6 46 59): every monomial of PD6 has packed degrees bounded by (104, 91, 117), and every integer evaluation on the Kronecker grid is bounded in absolute value by MD6 46 59. The bound is the hypothesis the Kronecker grid lemma needs to conclude D6 = 0 from the 93 grid evaluations.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of the hex identity R = F * q + r

import Definitions.hex_e2.hex_a4.Def_HodgeComputerDiagonalPermutationHexGridDefs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Theorems.hex_31.hex_c2.Thm_HodgeComputer_Formal_KroneckerCheck_mvPoly3_eq_zero_of_kronecker_grid
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
set_option autoImplicit false
open MvPolynomial PolynomialEncoding.KroneckerCheck

theorem HodgeComputer.DiagonalPermutation.HexD6RespectsBound : RespectsBound 46 59 PD6 ⟨104, 91, 117, MD6 46 59⟩ := by sorry
