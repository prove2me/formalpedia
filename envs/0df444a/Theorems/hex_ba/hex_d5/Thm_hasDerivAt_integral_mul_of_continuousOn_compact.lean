-- Prove2me | Theorems.hex_ba.hex_d5.Thm_hasDerivAt_integral_mul_of_continuousOn_compact
-- name    : hasDerivAt_integral_mul_of_continuousOn_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:36.327929+00:00
-- url     : https://prove2.me/theorems/bad5267f-94da-5dea-9b4b-64bbed8f0122
-- title:
--   has Deriv At integral mul of continuous On compact: has Deriv At integral mul of continuous On compact
-- statement:
--   A fixed integrable scalar weight can be included in compact-domain differentiation.
--   Only the kernel and its derivative must be jointly continuous; the weight may be singular
--   on the boundary of the integration domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ParametricIntegral.lean#L125-L160
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ParametricIntegral.lean#L125-L160

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory Set
open scoped Topology
variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem hasDerivAt_integral_mul_of_continuousOn_compact
    [TopologicalSpace α] [BorelSpace α] [T2Space α]
    {μ : Measure α} {K : Set α} (hK : IsCompact K)
    {g : α → ℂ} (hg : IntegrableOn g K μ)
    {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U)
    {F F' : ℂ → α → ℂ}
    (hF : ContinuousOn (fun p : ℂ × α => F p.1 p.2) (U ×ˢ K))
    (hF' : ContinuousOn (fun p : ℂ × α => F' p.1 p.2) (U ×ˢ K))
    (hd : ∀ z ∈ U, ∀ a ∈ K, HasDerivAt (fun w => F w a) (F' z a) z) :
    HasDerivAt (fun z => ∫ a in K, g a * F z a ∂μ)
      (∫ a in K, g a * F' x a ∂μ) x := by sorry
