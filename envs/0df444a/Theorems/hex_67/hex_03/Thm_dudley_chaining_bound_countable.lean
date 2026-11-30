-- Prove2me | Theorems.hex_67.hex_03.Thm_dudley_chaining_bound_countable
-- name    : dudley_chaining_bound_countable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:23.596132+00:00
-- url     : https://prove2.me/theorems/6703af09-c2cb-5928-8f45-f0374551d7da
-- title:
--   dudley chaining bound countable: dudley chaining bound countable
-- statement:
--   **Dudley Chaining Bound for Countable Supremum**
--
--   For a σ-sub-Gaussian process over a countable dense sequence from a totally bounded set s,
--   the expected supremum is bounded by the entropy integral:
--     𝔼[sup_n X(tₙ)] ≤ 12√2 · σ · ∫₀^D √(log N(ε,s)) dε
--
--   where {tₙ} is a dense sequence in s. The constant 12√2 ≈ 17 arises from transitive projection
--   in the dyadic chaining argument.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L1011-L2510
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L1011-L2510

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
set_option autoImplicit false
open Set Metric Real MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {A : Type v} [PseudoMetricSpace A]
set_option maxHeartbeats 400000

theorem dudley_chaining_bound_countable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam s ≤ D)
    -- Centering assumption: process is centered at a base point
    (t₀ : A) (ht₀ : t₀ ∈ s) (hcenter : ∀ ω, X t₀ ω = 0)
    -- Sub-Gaussian hypotheses
    (hX_meas : ∀ t, Measurable (X t))
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ, Integrable (fun ω => Real.exp (l * (X t ω - X s ω))) μ)
    -- Finiteness and continuity for limit argument
    (hfinite : entropyIntegralENNReal s D ≠ ⊤)
    (hcont : ∀ ω, Continuous (fun (t : ↥s) => X t.1 ω)) :
    ∫ ω, ⨆ n : ℕ, X (denseSeqInTB hs ⟨t₀, ht₀⟩ n).1 ω ∂μ ≤ (12 * Real.sqrt 2) * σ * entropyIntegral s D := by sorry
