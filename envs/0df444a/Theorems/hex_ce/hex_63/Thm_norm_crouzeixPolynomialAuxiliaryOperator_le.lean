-- Prove2me | Theorems.hex_ce.hex_63.Thm_norm_crouzeixPolynomialAuxiliaryOperator_le
-- name    : norm_crouzeixPolynomialAuxiliaryOperator_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:35:40.620008+00:00
-- url     : https://prove2.me/theorems/ce635d0f-f5d7-5eb6-8a6d-44646965cd1e
-- title:
--   norm crouzeix Polynomial Auxiliary Operator le: norm crouzeix Polynomial Auxiliary Operator le
-- statement:
--   The explicit contour-length bound specialized to the conjugate boundary
--   values of a polynomial.
--
--   Source: https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/AuxOperator.lean#L174-L184
-- source:
--   https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/AuxOperator.lean#L174-L184

import Definitions.hex_c9.hex_c3.Def_Operator_Crouzeix_ContourIntegral
import Definitions.hex_90.hex_f9.Def_Operator_Crouzeix_SmoothApprox
import Definitions.hex_bd.hex_0b.Def_Operator_NumericalRange_Bounded
import Definitions.hex_61.hex_2e.Def_Operator_SpectralSet_SpectrumInNR
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Definitions.hex_77.hex_fd.Def_Operator_Crouzeix_AuxOperator
set_option autoImplicit false
open Complex Set spectrum
open scoped InnerProductSpace Real Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_crouzeixPolynomialAuxiliaryOperator_le (A : E →L[ℂ] E)
    (Omega : SmoothJordanDomain) (p : Polynomial ℂ) {C : ℝ}
    (hbound : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖deriv Omega.boundaryParam t •
        (star (Polynomial.eval (Omega.boundaryParam t) p) •
          resolvent A (Omega.boundaryParam t))‖ ≤ C) :
    ‖crouzeixPolynomialAuxiliaryOperator A Omega p‖ ≤
      ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * (2 * Real.pi * C) := by sorry
