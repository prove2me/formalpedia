-- Prove2me | Theorems.hex_7b.hex_df.Thm_Kyprianou_Ch10_Grey_compound_cumulant_remainder_at_infinity
-- name    : Kyprianou.Ch10.Grey.compound_cumulant_remainder_at_infinity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:15:58.96415+00:00
-- url     : https://prove2.me/theorems/7bdfcaca-942c-5b9f-a062-91d41da1ae97
-- title:
--   The compound branching cumulant has its exact linear floor and limiting remainder
-- statement:
--   Integrate the branching equation after the exponential integrating factor and pass the bounded jump deficit to its limit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.compound_cumulant_remainder_at_infinity (T : Mechanism.Parameters) (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (c rate : ℝ) (hc : 0 < c) (hrate : 0 ≤ rate) (ℓ : ℝ → ℝ)
    (hCont : ContinuousOn ℓ (Ici 0))
    (hℓ : ∀ q : ℝ, 0 ≤ q → 0 ≤ ℓ q ∧ ℓ q ≤ 1)
    (hLim : Tendsto ℓ atTop (nhds 1))
    (hψ : ∀ q : ℝ, 0 ≤ q → Mechanism.psi T q.toNNReal = c*q - rate*ℓ q)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ θ : Time, (θ : ℝ)*Real.exp (-c*t) ≤ u t θ) ∧
    Tendsto (fun θ : Time => u t θ - (θ : ℝ)*Real.exp (-c*t)) atTop
      (nhds (rate/c * (1-Real.exp (-c*t)))) := by sorry
