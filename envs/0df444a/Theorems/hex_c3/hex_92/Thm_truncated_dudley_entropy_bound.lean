-- Prove2me | Theorems.hex_c3.hex_92.Thm_truncated_dudley_entropy_bound
-- name    : truncated_dudley_entropy_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:08:28.072068+00:00
-- url     : https://prove2.me/theorems/c392f423-aa13-5ec2-9acd-95649cf87ef6
-- title:
--   truncated dudley entropy bound: truncated dudley entropy bound
-- statement:
--   Truncated Dudley entropy bound for the global oscillation of a process.
--
--   If `0 < δ ≤ D / 4`, pairwise increments on `T` are sub-Gaussian with variance proxy
--   `dist x y ^ 2`, and `T` is totally bounded, then the expected global oscillation is bounded
--   by twice the expected local oscillation at scale `δ` plus a truncated integral of the library
--   metric-entropy integrand `sqrtEntropy`. The half-scale appears because the internal centered
--   covering proof is compared to the library's more general net cardinality.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L2190-L2227
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L2190-L2227

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]

theorem truncated_dudley_entropy_bound
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ}
  {D : ℝ} {δ : ℝ} (hδ : 0 < δ) (hδD : δ ≤ D / 4)
  (h_diam : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ D)
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) P)
  (hT_totallyBounded : TotallyBounded T)
  (h_T_nonempty : T.Nonempty)
  (h_integrable_global : Integrable (fun ω => globalOsc (X ω) T) P)
  (h_integrable_local : Integrable (fun ω => localOsc (X ω) T δ) P) :
  ∫ ω, globalOsc (X ω) T ∂P ≤
    2 * ∫ ω, localOsc (X ω) T δ ∂P +
      32 * ∫ ε in Set.Icc (δ / 4) D, sqrtEntropy (ε / 2) T := by sorry
