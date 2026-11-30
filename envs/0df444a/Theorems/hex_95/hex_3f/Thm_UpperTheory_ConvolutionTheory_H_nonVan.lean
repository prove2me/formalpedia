-- Prove2me | Theorems.hex_95.hex_3f.Thm_UpperTheory_ConvolutionTheory_H_nonVan
-- name    : UpperTheory.ConvolutionTheory.H.nonVan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:48:02.218169+00:00
-- url     : https://prove2.me/theorems/953fdaff-372a-5988-964e-0ccb6469f754
-- title:
--   H: non Van
-- statement:
--   The H construction uses the non Van property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/NonVan.lean#L115-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/NonVan.lean#L115-L177

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_9b.hex_1f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_NonVan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
open UpperTheory.ConvolutionTheory.H.NonVanishingCharacter

theorem UpperTheory.ConvolutionTheory.H.nonVan :
    ∀ (n : ℕ) (t : ℂ), ‖t‖ < 1 → ∀ (z : Fin n → ℂˣ) (m : ℕ),
      ∃ a : Fin n → ℤ, Gap m a ∧ (∀ i, 0 ≤ a i) ∧ evalAt z (symSum (monomial a * dPol n t)) ≠ 0 := by sorry
