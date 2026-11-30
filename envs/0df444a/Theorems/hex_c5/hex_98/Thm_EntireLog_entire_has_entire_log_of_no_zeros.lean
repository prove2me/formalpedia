-- Prove2me | Theorems.hex_c5.hex_98.Thm_EntireLog_entire_has_entire_log_of_no_zeros
-- name    : EntireLog.entire_has_entire_log_of_no_zeros
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:07:00.696109+00:00
-- url     : https://prove2.me/theorems/c5986af7-ebc5-5730-9e16-73e4043e303f
-- title:
--   Entire Log: entire has entire log of no zeros
-- statement:
--   The Entire Log construction uses the entire has entire log of no zeros property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/EntireLog.lean#L31-L98
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/EntireLog.lean#L31-L98

import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
set_option autoImplicit false
open Complex Filter Topology
open scoped Topology
open EntireLog

theorem EntireLog.entire_has_entire_log_of_no_zeros
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = Complex.exp (g z) := by sorry
