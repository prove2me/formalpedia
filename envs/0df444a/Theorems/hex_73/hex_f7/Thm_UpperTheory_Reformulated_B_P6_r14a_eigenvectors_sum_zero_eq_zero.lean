-- Prove2me | Theorems.hex_73.hex_f7.Thm_UpperTheory_Reformulated_B_P6_r14a_eigenvectors_sum_zero_eq_zero
-- name    : UpperTheory.Reformulated.B.P6.r14a.eigenvectors_sum_zero_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:14:56.4477+00:00
-- url     : https://prove2.me/theorems/73f7e453-9822-4496-9b84-31b5e46b1358
-- title:
--   r14a: eigenvectors sum zero eq zero
-- statement:
--   The r14a construction uses the eigenvectors sum zero eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/EigenvectorsSumZeroEqZero.lean#L5-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/EigenvectorsSumZeroEqZero.lean#L5-L61

import Mathlib
import Definitions.hex_b4.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_EigenvectorsSumZeroEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.P6 UpperTheory.Reformulated.B.P6.r14a

theorem UpperTheory.Reformulated.B.P6.r14a.eigenvectors_sum_zero_eq_zero {ι κ A : Type} [DecidableEq ι] [AddCommGroup A] [Module ℂ A]
    (T : κ → Module.End ℂ A) (f : ι → κ → ℂ) (hf : Function.Injective f) :
    ∀ (s : Finset ι) (v : ι → A), (∀ i ∈ s, ∀ k, T k (v i) = f i k • v i) →
      ∑ i ∈ s, v i = 0 → ∀ i ∈ s, v i = 0 := by sorry
