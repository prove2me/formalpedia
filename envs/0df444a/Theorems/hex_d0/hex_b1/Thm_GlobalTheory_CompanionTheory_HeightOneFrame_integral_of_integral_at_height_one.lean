-- Prove2me | Theorems.hex_d0.hex_b1.Thm_GlobalTheory_CompanionTheory_HeightOneFrame_integral_of_integral_at_height_one
-- name    : GlobalTheory.CompanionTheory.HeightOneFrame.integral_of_integral_at_height_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:14.40095+00:00
-- url     : https://prove2.me/theorems/d0b1e1d3-8231-5b17-8f0d-28aeb022bd59
-- title:
--   Height One Frame: integral of integral at height one
-- statement:
--   The Height One Frame construction uses the integral of integral at height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/QuadraticCharacterPrescribedPlaces.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/QuadraticCharacterPrescribedPlaces.lean#L8-L33

import Mathlib
import Definitions.hex_7f.hex_c7.Def_GroundTheory_ArithmeticGeometry_ToricVarieties_KrullDomain
import Definitions.hex_51.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_QuadraticCharacterPrescribedPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeightOneFrame

theorem GlobalTheory.CompanionTheory.HeightOneFrame.integral_of_integral_at_height_one :
    ∀ (A Ω : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field Ω]
      [Algebra A Ω] [IsFractionRing A Ω] (E : Type) [AddCommGroup E] [Module Ω E] (r : ℕ)
      (b b' : Fin r → E), LinearIndependent Ω b →
      (∀ P : PrimeSpectrum A, P.asIdeal.height = 1 → ∀ i, ∃ (s : A) (c : Fin r → A),
        s ∉ P.asIdeal ∧ algebraMap A Ω s • b' i = ∑ k, algebraMap A Ω (c k) • b k) →
      (∀ i, b' i ∈ Submodule.span Ω (Set.range b)) →
      ∀ i, ∃ c : Fin r → A, b' i = ∑ k, algebraMap A Ω (c k) • b k := by sorry
