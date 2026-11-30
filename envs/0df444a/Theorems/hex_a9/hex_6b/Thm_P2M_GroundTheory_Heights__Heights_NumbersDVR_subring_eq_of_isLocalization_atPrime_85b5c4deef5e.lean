-- Prove2me | Theorems.hex_a9.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_subring_eq_of_isLocalization_atPrime_85b5c4deef5e
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_subring_eq_of_isLocalization_atPrime_85b5c4deef5e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:13:59.431458+00:00
-- url     : https://prove2.me/theorems/a96b7c27-ce6d-462b-951f-2d0d30290275
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR subring eq of is Localization at Prime 85b5c4deef5e: P2 M Ground Theory Heights  Heights Numbers DVR subring eq of is Localization at Prime 85b5c4deef5e
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR subring eq of is Localization at Prime 85b5c4deef5e construction uses the P2 M Ground Theory Heights  Heights Numbers DVR subring eq of is Localization at Prime 85b5c4deef5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocMax.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocMax.lean#L14-L34

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_6c.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_subring_eq_of_isLocalization_atPrime_85b5c4deef5e {F : Type*} [Field F] {B R₁ R₂ : Subring F}
    (h₁ : B ≤ R₁) (h₂ : B ≤ R₂) (𝔭 : Ideal B) [𝔭.IsPrime]
    (hl₁ : letI := (Subring.inclusion h₁).toAlgebra; IsLocalization.AtPrime R₁ 𝔭)
    (hl₂ : letI := (Subring.inclusion h₂).toAlgebra; IsLocalization.AtPrime R₂ 𝔭) : R₁ = R₂ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«subring_eq_of_isLocalization_atPrime» := P2M_GroundTheory_Heights__Heights_NumbersDVR_subring_eq_of_isLocalization_atPrime_85b5c4deef5e
