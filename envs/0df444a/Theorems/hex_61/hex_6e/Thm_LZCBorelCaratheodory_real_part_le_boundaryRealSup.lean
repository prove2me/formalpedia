-- Prove2me | Theorems.hex_61.hex_6e.Thm_LZCBorelCaratheodory_real_part_le_boundaryRealSup
-- name    : LZCBorelCaratheodory.real_part_le_boundaryRealSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:17:15.528028+00:00
-- url     : https://prove2.me/theorems/616e7e44-6b74-44cc-9460-9d60f8639451
-- title:
--   LZCBorel Caratheodory: real part le boundary Real Sup
-- statement:
--   The LZCBorel Caratheodory construction uses the real part le boundary Real Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/BorelCaratheodory.lean#L41-L47
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/BorelCaratheodory.lean#L41-L47

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
open LZCBorelCaratheodory
noncomputable section

theorem LZCBorelCaratheodory.real_part_le_boundaryRealSup (g : ℂ → ℂ) (R : ℝ)
    (h_bdd : BddAbove {x | ∃ ζ : ℂ, ‖ζ‖ = R ∧ x = (g ζ).re})
    {ζ : ℂ} (hζ : ‖ζ‖ = R) :
    (g ζ).re ≤ boundaryRealSup g R := by sorry
