-- Prove2me | Theorems.hex_58.hex_41.Thm_dudley_chaining_bound_core
-- name    : dudley_chaining_bound_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:21.756053+00:00
-- url     : https://prove2.me/theorems/5841463c-558e-536b-8842-3d8682eab20b
-- title:
--   dudley chaining bound core: dudley chaining bound core
-- statement:
--   **Core Dudley Discrete Bound**
--
--   Bounds the expected supremum of a sub-Gaussian process over a finite dyadic net at level K:
--
--     𝔼[sup_{u ∈ nets_K} (X u - X t₀)] ≤ (6√2) σ · dyadicRHS(s, D, K+1)
--
--   **Proof outline:**
--   1. Telescope via transitive projection: X u - X t₀ = SBase + ∑ₖ SΔ_trans k
--   2. Bound base term: 𝔼[SBase] ≤ (2√2) σ · dyadicRHS
--   3. Bound increments: 𝔼[∑ₖ SΔ_trans k] ≤ (4√2) σ · dyadicRHS
--
--   **Key insight:** Transitive projection gives dist ≤ εₖ (not 3εₖ/2) and
--   |pairs| ≤ |nets_{k+1}| (not |nets_K|), improving the constant from 11√2 to 6√2.
--
--   The tail term is handled separately in `dudley_chaining_bound_countable`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L150-L956
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L150-L956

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

theorem dudley_chaining_bound_core {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam s ≤ D)
    (K : ℕ) (hK : 1 ≤ K)
    (hX_meas : ∀ t, Measurable (X t))
    (hX_int : ∀ t s : A, Integrable (fun ω => X t ω - X s ω) μ)
    (hX_centered : ∀ t s : A, ∫ ω, (X t ω - X s ω) ∂μ = 0)
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ, Integrable (fun ω => Real.exp (l * (X t ω - X s ω))) μ)
    (dn : DyadicNets s D)
    (hcard_bound : ∀ k, (dn.nets k).card ≤ (coveringNumber (dyadicScale D (k + 1)) s).untop
        (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD (k + 1)) hs)))
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (t₀ : A) :
    ∫ ω, (dn.nets K).sup' (hnet_nonempty K) (fun u => X u ω - X t₀ ω) ∂μ ≤
        (6 * Real.sqrt 2) * σ * dyadicRHS_real s D (K + 1) := by sorry
