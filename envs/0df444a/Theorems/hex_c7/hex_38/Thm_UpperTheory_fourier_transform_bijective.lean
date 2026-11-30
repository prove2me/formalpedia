-- Prove2me | Theorems.hex_c7.hex_38.Thm_UpperTheory_fourier_transform_bijective
-- name    : UpperTheory.fourier_transform_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:26.326732+00:00
-- url     : https://prove2.me/theorems/c738f876-d511-549c-bfb7-363ab7d1bc7a
-- title:
--   Upper Theory: fourier transform bijective
-- statement:
--   The Upper Theory construction uses the fourier transform bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FourierTransformBijective.lean#L297-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FourierTransformBijective.lean#L297-L365

import Mathlib
import Definitions.hex_c7.hex_34.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FourierTransformBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric

theorem UpperTheory.fourier_transform_bijective :
    ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] (ψ : AddChar K ℂ),
        IsLocallyConstant ψ → (∃ t, ψ t ≠ 1) → ∀ (κ : Type) [Fintype κ],
        ∃ T : ((κ → K) → ℂ) →ₗ[ℂ] ((κ → K) → ℂ),
          Set.BijOn T {f | IsLocallyConstant f ∧ HasCompactSupport f} {f | IsLocallyConstant f ∧ HasCompactSupport f} ∧
          (∀ f : (κ → K) → ℂ, IsLocallyConstant f → HasCompactSupport f → ∀ a y : κ → K,
            T (fun x => f (x + a)) y = ψ (-(dotProduct a y)) * T f y) ∧
          (∀ f : (κ → K) → ℂ, IsLocallyConstant f → HasCompactSupport f → ∀ b y : κ → K,
            T (fun x => ψ (dotProduct x b) * f x) y = T f (y + b)) := by sorry
