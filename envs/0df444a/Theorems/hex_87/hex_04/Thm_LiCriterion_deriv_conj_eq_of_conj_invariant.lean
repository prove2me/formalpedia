-- Prove2me | Theorems.hex_87.hex_04.Thm_LiCriterion_deriv_conj_eq_of_conj_invariant
-- name    : LiCriterion.deriv_conj_eq_of_conj_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:17:08.744387+00:00
-- url     : https://prove2.me/theorems/87046a1e-17a0-458f-83f8-ff594e05620c
-- title:
--   Li Criterion: deriv conj eq of conj invariant
-- statement:
--   If `f` commutes with complex conjugation, then so does `deriv f` (with `deriv` using the
--   `0`-convention at nondifferentiable points).
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Pringsheim.lean#L34-L68
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Pringsheim.lean#L34-L68

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
set_option autoImplicit false
open Complex
open scoped ComplexConjugate
open LiCriterion

theorem LiCriterion.deriv_conj_eq_of_conj_invariant (f : ℂ → ℂ) (hf : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    deriv f (conj z) = conj (deriv f z) := by sorry
