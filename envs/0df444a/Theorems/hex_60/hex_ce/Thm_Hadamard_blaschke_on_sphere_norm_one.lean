-- Prove2me | Theorems.hex_60.hex_ce.Thm_Hadamard_blaschke_on_sphere_norm_one
-- name    : Hadamard.blaschke_on_sphere_norm_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:58:16.110068+00:00
-- url     : https://prove2.me/theorems/60ce531c-d6b9-4ecc-9067-0d022474dee7
-- title:
--   Hadamard: blaschke on sphere norm one
-- statement:
--   On the circle `|z|=R`, the elementary factor `B_a(z) = (R^2 - conj a * z)/(R (z - a))` has
--   unit modulus.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L1290-L1332
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L1290-L1332

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard

theorem Hadamard.blaschke_on_sphere_norm_one (a z : ℂ) (R : ℝ)
    (hz : ‖z‖ = R) (ha : ‖a‖ < R) :
    ‖(R^2 - (conj a) * z) / (R * (z - a))‖ = 1 := by sorry
