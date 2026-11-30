-- Prove2me | Theorems.hex_d1.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_X_pow_mul_C_pow_ef7dd26714a3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_X_pow_mul_C_pow_ef7dd26714a3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:35:02.032176+00:00
-- url     : https://prove2.me/theorems/d1f042b3-8b0e-5539-9635-c9fab7cd4796
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod X pow mul C pow ef7dd26714a3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod X pow mul C pow ef
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod X pow mul C pow ef7dd26714a3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod X pow mul C pow ef7dd26714a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L30-L37

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_X_pow_mul_C_pow_ef7dd26714a3 {A σ : Type*} [CommRing A] (s : Finset σ) (t d : σ → ℕ) (b : σ → A)
    (a : A) :
    Polynomial.C a * ∏ x ∈ s, (Polynomial.X ^ t x * Polynomial.C (b x)) ^ d x =
      Polynomial.X ^ (∑ x ∈ s, d x * t x) *
        (Polynomial.C a * ∏ x ∈ s, Polynomial.C (b x) ^ d x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«prod_X_pow_mul_C_pow» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_X_pow_mul_C_pow_ef7dd26714a3
