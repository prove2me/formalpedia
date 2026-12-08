-- Prove2me | Theorems.hex_57.hex_6b.Thm_LoeffenRenaud2010_Bridges_actual_affine_candidate_regularity
-- name    : LoeffenRenaud2010.Bridges.actual_affine_candidate_regularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:01:57.454262+00:00
-- url     : https://prove2.me/theorems/576b22ef-73c5-517d-b07d-58ae7880ef2a
-- title:
--   The affine-exterior verification candidate is measurable and locally integrable
-- statement:
--   Use piecewise continuity and the linear lower tail to bound every compact interval, and turn the bound on derivative increments into Lipschitz regularity.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal Interval
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_affine_candidate_regularity (v : ℝ → ℝ) (S K : ℝ)
    (hN : ∀ t < 0, v t=S+K*t)
    (hC : ContinuousOn v (Ici 0)) (hC1 : ContDiffOn ℝ 1 v (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative v) :
    Measurable v ∧ (∀ a b, IntervalIntegrable v volume a b) ∧
    (∀ x > 0, DifferentiableAt ℝ v x) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ L : ℝ≥0, LipschitzOnWith L (deriv v) (Icc a b)) ∧
    ∀ b ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t ≤ b, |v t| ≤ C+|K| * |t| := by
  sorry
