-- Prove2me | Theorems.hex_75.hex_1e.Thm_HodgeComputer_DiagonalPermutation_VanishJ3Mu000002HevSliceS05
-- name    : HodgeComputer.DiagonalPermutation.VanishJ3Mu000002HevSliceS05
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T03:37:01.139066+00:00
-- url     : https://prove2.me/theorems/751e6f69-817a-57db-8e1a-097b33294356
-- title:
--   Diagonal-permutation vanishing grid (j=3, mu=000002): Kronecker evaluations vanish on slice VanishJ3Mu000002HevSliceS05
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

theorem HodgeComputer.DiagonalPermutation.VanishJ3Mu000002HevSliceS05 : (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-21) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-20) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-19) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-18) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) 18 t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) 19 t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) 20 t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) 21 t) PV000002 = 0) := by sorry
