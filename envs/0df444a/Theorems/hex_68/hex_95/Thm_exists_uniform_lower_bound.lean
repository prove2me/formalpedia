-- Prove2me | Theorems.hex_68.hex_95.Thm_exists_uniform_lower_bound
-- name    : exists_uniform_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:44.96902+00:00
-- url     : https://prove2.me/theorems/68950e81-d661-5676-9264-16a22fde5c25
-- title:
--   exists uniform lower bound: exists uniform lower bound
-- statement:
--   Uniform lower bounds on compact parameter sets.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6752-L6784
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6752-L6784

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem exists_uniform_lower_bound {K : Set ℝ} (hK : IsCompact K) {T : ℝ → E →L[ℂ] E}
    (hT : ContinuousOn T K) (hloc : ∀ p ∈ K, ∃ g > 0, ∀ x, g * ‖x‖ ≤ ‖T p x‖) :
    ∃ c > 0, ∀ p ∈ K, ∀ x, c * ‖x‖ ≤ ‖T p x‖ := by sorry
