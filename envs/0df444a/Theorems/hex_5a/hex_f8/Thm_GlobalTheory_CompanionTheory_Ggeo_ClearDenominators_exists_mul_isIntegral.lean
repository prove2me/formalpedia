-- Prove2me | Theorems.hex_5a.hex_f8.Thm_GlobalTheory_CompanionTheory_Ggeo_ClearDenominators_exists_mul_isIntegral
-- name    : GlobalTheory.CompanionTheory.Ggeo.ClearDenominators.exists_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:33.262615+00:00
-- url     : https://prove2.me/theorems/5af8134d-32ec-4e53-bf33-989a337b86f2
-- title:
--   Clear Denominators: exists mul is Integral
-- statement:
--   The Clear Denominators construction uses the exists mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntegralOverLocalizationScaled.lean#L40-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntegralOverLocalizationScaled.lean#L40-L88

import Mathlib
import Definitions.hex_14.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralOverLocalizationScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.ClearDenominators
open Polynomial

theorem GlobalTheory.CompanionTheory.Ggeo.ClearDenominators.exists_mul_isIntegral :
    ∀ {o K : Type} [CommRing o] [Field K] [Algebra o K] (A : Subalgebra o K) (R : Subring K),
      (∀ a ∈ A, a ∈ R) → (∀ r ∈ R, ∃ u ∈ A, ∃ v ∈ A, v ≠ 0 ∧ v⁻¹ ∈ R ∧ r = u / v) →
      ∀ (t : K), IsIntegral R t → ∃ v ∈ A, v ≠ 0 ∧ v⁻¹ ∈ R ∧ IsIntegral A (v * t) := by sorry
