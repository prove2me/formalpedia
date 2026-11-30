-- Prove2me | Theorems.hex_a6.hex_43.Thm_LZCBorelCaratheodory_borel_caratheodory_point
-- name    : LZCBorelCaratheodory.borel_caratheodory_point
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:07:02.25825+00:00
-- url     : https://prove2.me/theorems/a6433127-4d16-4dd1-9b41-770e4bee1bbe
-- title:
--   LZCBorel Caratheodory: borel caratheodory point
-- statement:
--   **Borel–Carathéodory Theorem (Point-wise version)**.
--
--   If `g : ℂ → ℂ` is holomorphic on the closed disk `‖z‖ ≤ R` and `r < R`, then for any
--   `z` with `‖z‖ ≤ r`, we have
--     `‖g z‖ ≤ (2r/(R-r)) * (A - Re(g(0))) + ‖g(0)‖`
--   where `A := sup {Re(g(ζ)) : ‖ζ‖ = R}`.
--
--   **Proof strategy**:
--   1. Use maximum modulus principle to show Re(g(w)) ≤ A for all ‖w‖ ≤ R
--   2. For any ε > 0, construct auxiliary function h_ε mapping ball(0,R) → ball(0,1)
--   3. Apply Schwarz lemma to h_ε
--   4. Take ε → 0 to get the final bound
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/BorelCaratheodory.lean#L308-L507
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/BorelCaratheodory.lean#L308-L507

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

theorem LZCBorelCaratheodory.borel_caratheodory_point (g : ℂ → ℂ) (R r : ℝ)
    (h_R : 0 < R) (h_r : r < R)
    (h_holo : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ g z)
    (h_bdd : BddAbove {x | ∃ ζ : ℂ, ‖ζ‖ = R ∧ x = (g ζ).re}) :
    ∀ z : ℂ, ‖z‖ ≤ r →
      ‖g z‖ ≤
        (2 * r / (R - r)) *
          (boundaryRealSup g R - (g 0).re) + ‖g 0‖ := by sorry
