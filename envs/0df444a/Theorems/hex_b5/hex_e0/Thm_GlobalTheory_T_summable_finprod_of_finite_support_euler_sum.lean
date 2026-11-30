-- Prove2me | Theorems.hex_b5.hex_e0.Thm_GlobalTheory_T_summable_finprod_of_finite_support_euler_sum
-- name    : GlobalTheory.T.summable_finprod_of_finite_support_euler_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:03:42.034258+00:00
-- url     : https://prove2.me/theorems/b5e0a322-855e-48c7-90b5-dd68142b084f
-- title:
--   T: summable finprod of finite support euler sum
-- statement:
--   The T construction uses the summable finprod of finite support euler sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SummableFinprodOfFiniteSupportEulerSumStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SummableFinprodOfFiniteSupportEulerSumStatement.lean#L6-L7

import Mathlib
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableFinprodOfFiniteSupportEulerSum
import Definitions.hex_90.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableFinprodOfFiniteSupportEulerSumStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.summable_finprod_of_finite_support_euler_sum : ∀ (ι : Type) [DecidableEq ι] (X : ι → Type) (x0 : ∀ v, X v) (a : ∀ v, X v → ℝ) (s : ι → ℝ), (∀ v x, 0 ≤ a v x) → (∀ v, a v (x0 v) = 1) → Summable s → (∀ v (C : Finset (X v)), x0 v ∉ C → ∑ x ∈ C, a v x ≤ s v) → Summable (fun f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} => ∏ᶠ v, a v (f.1 v)) := by sorry
