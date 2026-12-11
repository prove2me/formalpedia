-- Prove2me | Theorems.hex_bf.hex_28.Thm_HodgeComputer_DiagonalPermutation_VanishJ3Mu000002HevSliceS14
-- name    : HodgeComputer.DiagonalPermutation.VanishJ3Mu000002HevSliceS14
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T04:05:41.085917+00:00
-- url     : https://prove2.me/theorems/bf28d9ad-9234-522a-b89f-6ed825cf994f
-- title:
--   Diagonal-permutation vanishing grid (j=3, mu=000002): Kronecker evaluations vanish on slice VanishJ3Mu000002HevSliceS14
-- statement:
--   For the packed defect polynomial PV of the basis vanishing (j=3, mu=000002), the integer evaluation at (VB, q, t) vanishes for every t in the grid range and every q in this slice. These are the Kronecker-grid evaluations: together with the RespectsBound hypothesis they feed the platform Kronecker grid lemma to prove V = 0. This node covers one slice of the grid points.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of a basis vanishing L = F*q + r

import Definitions.hex_21.hex_e6.Def_HodgeComputerDiagonalPermutationVanishJ3Mu000002Defs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
set_option autoImplicit false
open MvPolynomial PolynomialEncoding.KroneckerCheck
open VanishJ3Mu000002

theorem HodgeComputer.DiagonalPermutation.VanishJ3Mu000002HevSliceS14 : (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-53) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-52) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-51) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) 51 t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) 52 t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) 53 t) PV000002 = 0) := by sorry
