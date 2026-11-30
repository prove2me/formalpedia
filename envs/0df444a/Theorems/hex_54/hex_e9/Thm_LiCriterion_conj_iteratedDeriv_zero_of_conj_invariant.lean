-- Prove2me | Theorems.hex_54.hex_e9.Thm_LiCriterion_conj_iteratedDeriv_zero_of_conj_invariant
-- name    : LiCriterion.conj_iteratedDeriv_zero_of_conj_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:39:43.718573+00:00
-- url     : https://prove2.me/theorems/54e9ebb8-3e6a-4322-8e4c-e17cbe27eeb0
-- title:
--   Li Criterion: conj iterated Deriv zero of conj invariant
-- statement:
--   In particular, a conjugation-invariant function has conjugation-invariant iterated derivatives
--   at `0`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Pringsheim.lean#L90-L94
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Pringsheim.lean#L90-L94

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

theorem LiCriterion.conj_iteratedDeriv_zero_of_conj_invariant (f : ℂ → ℂ) (hf : ∀ z, f (conj z) = conj (f z))
    (n : ℕ) :
    conj ((deriv^[n] f) 0) = (deriv^[n] f) 0 := by sorry
