-- Prove2me | Theorems.hex_8f.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_coeff_neg_outerDot_pow_f8f70f9c2bad
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_coeff_neg_outerDot_pow_f8f70f9c2bad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:54:09.805917+00:00
-- url     : https://prove2.me/theorems/8f1c5601-74e3-4aa8-a0a2-6198de416b92
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B coeff neg outer Dot pow f8f70f9c2bad: P2 M Ground Theory Heights  Heights Theorem B coeff neg outer Dot pow f8f70f9c2bad
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B coeff neg outer Dot pow f8f70f9c2bad construction uses the P2 M Ground Theory Heights  Heights Theorem B coeff neg outer Dot pow f8f70f9c2bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCFlPos.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCFlPos.lean#L23-L39

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_e6.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PFlagVandermondeHomogeneous
import Definitions.hex_48.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PCFlPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset

theorem P2M_GroundTheory_Heights__Heights_TheoremB_coeff_neg_outerDot_pow_f8f70f9c2bad (σ : Type*) [Fintype σ] (m : σ →₀ ℕ) (n : ℕ) :
    coeff m ((-outerDot σ ℚ) ^ n) =
      if m.sum (fun _ e => e) = n then monomial m ((-1) ^ n * (m.multinomial : ℚ)) else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«coeff_neg_outerDot_pow» := P2M_GroundTheory_Heights__Heights_TheoremB_coeff_neg_outerDot_pow_f8f70f9c2bad
