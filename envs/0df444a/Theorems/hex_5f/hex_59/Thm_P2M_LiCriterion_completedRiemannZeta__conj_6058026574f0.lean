-- Prove2me | Theorems.hex_5f.hex_59.Thm_P2M_LiCriterion_completedRiemannZeta__conj_6058026574f0
-- name    : P2M_LiCriterion_completedRiemannZeta__conj_6058026574f0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:39:57.447132+00:00
-- url     : https://prove2.me/theorems/5f594efd-076b-489a-8d9e-872cce7cbf12
-- title:
--   P2 M Li Criterion completed Riemann Zeta  conj 6058026574f0: P2 M Li Criterion completed Riemann Zeta  conj 6058026574f0
-- statement:
--   `completedRiemannZeta₀` commutes with complex conjugation.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Pringsheim.lean#L189-L192
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Pringsheim.lean#L189-L192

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
open MeasureTheory

theorem P2M_LiCriterion_completedRiemannZeta__conj_6058026574f0 (s : ℂ) :
    completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by sorry

alias «LiCriterion».«completedRiemannZeta₀_conj» := P2M_LiCriterion_completedRiemannZeta__conj_6058026574f0
