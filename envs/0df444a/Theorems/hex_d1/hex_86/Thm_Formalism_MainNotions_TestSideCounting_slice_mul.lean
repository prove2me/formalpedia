-- Prove2me | Theorems.hex_d1.hex_86.Thm_Formalism_MainNotions_TestSideCounting_slice_mul
-- name    : Formalism.MainNotions.TestSideCounting.slice_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:36:38.886699+00:00
-- url     : https://prove2.me/theorems/d186200b-dc8f-5b64-8f5e-09f6d24b48b0
-- title:
--   Test Side Counting: slice mul
-- statement:
--   The Test Side Counting construction uses the slice mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FilterOfSupported.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FilterOfSupported.lean#L67-L70

import Definitions.hex_42.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_CloudBStepOfRho
import Definitions.hex_13.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FilterOfSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {K : Type} [Field K] {S τ : Type} [DecidableEq S] (A : Finset S)

theorem Formalism.MainNotions.TestSideCounting.slice_mul (γ : MvPolynomial (S × τ) K →ₗ[K] K) (P Q : MvPolynomial (S × τ) K)
    (hP : P ∈ supported K {v : S × τ | v.1 ∈ A}) (hQ : Q ∈ supported K {v : S × τ | v.1 ∉ A}) :
    slice A γ (P * Q) = γ Q • P := by sorry
