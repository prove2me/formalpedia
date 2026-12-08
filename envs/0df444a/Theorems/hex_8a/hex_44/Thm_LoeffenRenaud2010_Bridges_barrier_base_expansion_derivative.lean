-- Prove2me | Theorems.hex_8a.hex_44.Thm_LoeffenRenaud2010_Bridges_barrier_base_expansion_derivative
-- name    : LoeffenRenaud2010.Bridges.barrier_base_expansion_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:00:48.26837+00:00
-- url     : https://prove2.me/theorems/8a44f5ea-a4fb-5639-8050-06e1aac5aa4d
-- title:
--   The affine barrier base has the integrated formula and derivative A
-- statement:
--   Expand its primitive and apply the fundamental theorem of calculus on compact positive intervals.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_base_expansion_derivative (W : ℝ → ℝ) (q m S K : ℝ) (hC : ContinuousOn W (Ici 0)) :
    (∀ x ≥ (0 : ℝ), LoeffenRenaud2010.base W q m S K x =
      S + K*(x-m*LoeffenRenaud2010.integratedScale W x +
        q*(∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z)) +
        S*q*LoeffenRenaud2010.integratedScale W x) ∧
    (∀ x > (0 : ℝ), HasDerivAt (LoeffenRenaud2010.base W q m S K)
      (LoeffenRenaud2010.A W q m S K x) x) := by
  sorry
