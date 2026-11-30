-- Prove2me | Theorems.hex_7c.hex_f9.Thm_LZCBorelCaratheodory_real_part_le_boundaryRealSup_closedBall
-- name    : LZCBorelCaratheodory.real_part_le_boundaryRealSup_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:24:50.83231+00:00
-- url     : https://prove2.me/theorems/7cf9445f-0d74-4f56-8928-7ce612946561
-- title:
--   LZCBorel Caratheodory: real part le boundary Real Sup closed Ball
-- statement:
--   On the closed ball `‖w‖ ≤ R`, the real part of `g` is bounded by the boundary
--   supremum. This follows from the maximum principle for harmonic functions.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/BorelCaratheodory.lean#L51-L124
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/BorelCaratheodory.lean#L51-L124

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

theorem LZCBorelCaratheodory.real_part_le_boundaryRealSup_closedBall (g : ℂ → ℂ) (R : ℝ)
    (_h_R : 0 < R)
    (h_holo : ∀ w : ℂ, ‖w‖ ≤ R → DifferentiableAt ℂ g w)
    (h_bdd : BddAbove {x | ∃ ζ : ℂ, ‖ζ‖ = R ∧ x = (g ζ).re})
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    (g w).re ≤ boundaryRealSup g R := by sorry
