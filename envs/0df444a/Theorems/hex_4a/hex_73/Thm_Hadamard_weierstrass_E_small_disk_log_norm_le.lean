-- Prove2me | Theorems.hex_4a.hex_73.Thm_Hadamard_weierstrass_E_small_disk_log_norm_le
-- name    : Hadamard.weierstrass_E_small_disk_log_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:33:03.907039+00:00
-- url     : https://prove2.me/theorems/4a7391ce-f5fc-5c09-ae0a-db37b0e3d46a
-- title:
--   Hadamard: weierstrass E small disk log norm le
-- statement:
--   The Hadamard construction uses the weierstrass E small disk log norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L1988-L2026
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L1988-L2026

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

theorem Hadamard.weierstrass_E_small_disk_log_norm_le (h : ℕ) (z : ℂ) (hz : ‖z‖ ≤ (1 / 2 : ℝ)) :
    Real.log ‖weierstrass_E h z‖ ≤ 4 * ‖z‖ ^ (h + 1) := by sorry
