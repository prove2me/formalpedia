-- Prove2me | Theorems.hex_87.hex_56.Thm_Renaud2019_Parisian_Bridges_m4ArithmeticGridReserveLocal
-- name    : Renaud2019.Parisian.Bridges.m4ArithmeticGridReserveLocal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:10:05.155765+00:00
-- url     : https://prove2.me/theorems/87562e85-cb3f-57d5-813d-6ef94a70007a
-- title:
--   Arithmetic grid reserve local
-- statement:
--   On a left-continuous finite grid policy, at each strictly later time up to and including the next grid node the reserve equals the current post-payment reserve plus the new Lévy increment.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

/-- On a left-continuous finite grid policy, at each strictly later time
up to and including the next grid node the reserve equals the current
post-payment reserve plus the new Lévy increment. -/

theorem Renaud2019.Parisian.Bridges.m4ArithmeticGridReserveLocal (X : ℝ≥0 → ℝ) (x : ℝ) (s h : ℝ≥0) (hh : 0 < h)
    (N : ℕ) (d : Fin N → ℝ) (j : Fin N) (u : ℝ≥0) (hu : 0 < u) (huh : u ≤ h) :
    let g (i : ℕ) := s+(i:ℝ≥0)*h
    let D (t : ℝ≥0) := ∑ i : Fin N, if g i < t then d i else 0
    x+X (g j+u)-D (g j+u) = (x+X (g j)-D (g j)-d j)+(X (g j+u)-X (g j)) := by sorry
