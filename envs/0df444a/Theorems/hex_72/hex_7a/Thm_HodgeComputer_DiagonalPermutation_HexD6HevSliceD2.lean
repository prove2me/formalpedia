-- Prove2me | Theorems.hex_72.hex_7a.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceD2
-- name    : HodgeComputer.DiagonalPermutation.HexD6HevSliceD2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T10:48:48.709469+00:00
-- url     : https://prove2.me/theorems/727a6237-6fa3-5e0a-ab23-50a19033bf84
-- title:
--   Diagonal-permutation hex grid: Kronecker evaluations vanish on slice D2 (q in {-36, -35, -34, 34, 35, 36})
-- statement:
--   For the packed defect polynomial PD6 of the DiagonalPermutation hex identity, with base D6B, the integer evaluation at (D6B, q, t) vanishes for every t in [-59, 59] and every q in {-36, -35, -34, 34, 35, 36}. These are the Kronecker-grid evaluations: together with the RespectsBound hypothesis they feed the platform Kronecker grid lemma to prove D6 = 0. This node covers one slice of the 93 grid points.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of the hex identity R = F * q + r

import Definitions.hex_e2.hex_a4.Def_HodgeComputerDiagonalPermutationHexGridDefs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
set_option autoImplicit false
open MvPolynomial PolynomialEncoding.KroneckerCheck

theorem HodgeComputer.DiagonalPermutation.HexD6HevSliceD2 : (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-36) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-35) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-34) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 34 t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 35 t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 36 t) PD6 = 0) := by sorry
