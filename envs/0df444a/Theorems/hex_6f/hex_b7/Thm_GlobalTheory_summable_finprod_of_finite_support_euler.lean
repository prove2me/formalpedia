-- Prove2me | Theorems.hex_6f.hex_b7.Thm_GlobalTheory_summable_finprod_of_finite_support_euler
-- name    : GlobalTheory.summable_finprod_of_finite_support_euler
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:08:22.221801+00:00
-- url     : https://prove2.me/theorems/6fb74b6d-5544-451a-aec4-65d7f82e1f98
-- title:
--   Global Theory: summable finprod of finite support euler
-- statement:
--   The Global Theory construction uses the summable finprod of finite support euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SummableFinprodOfFiniteSupportEulerSum.lean#L8-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SummableFinprodOfFiniteSupportEulerSum.lean#L8-L64

import Mathlib
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableFinprodOfFiniteSupportEulerSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory

theorem GlobalTheory.summable_finprod_of_finite_support_euler : ∀ (ι : Type) [DecidableEq ι] (X : ι → Type) (x0 : ∀ v, X v)
    (a : ∀ v, X v → ℝ) (s : ι → ℝ), (∀ v x, 0 ≤ a v x) → (∀ v, a v (x0 v) = 1) → Summable s →
    (∀ v (C : Finset (X v)), x0 v ∉ C → ∑ x ∈ C, a v x ≤ s v) →
    Summable (fun f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} => ∏ᶠ v, a v (f.1 v)) := by sorry
