-- Prove2me | Theorems.hex_a4.hex_00.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_flagIntegral_monomial_f668a30348a0
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_flagIntegral_monomial_f668a30348a0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:54:41.241803+00:00
-- url     : https://prove2.me/theorems/a400772c-b64f-5b55-b0e9-a0f5d3ae9366
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B flag Integral monomial f668a30348a0: P2 M Ground Theory Heights  Heights Theorem B flag Integral monomial f668a30348a0
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B flag Integral monomial f668a30348a0 construction uses the P2 M Ground Theory Heights  Heights Theorem B flag Integral monomial f668a30348a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCFlPos.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCFlPos.lean#L41-L52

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_flagIntegral_monomial_f668a30348a0 (f N : ℕ) (m : Fin f × Fin N →₀ ℕ) :
    RestTerms.flagIntegral f N (monomial m 1) =
      coeff m (RestTerms.blockVandermonde f N) * m.prod (fun _ e => (e.factorial : ℚ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«flagIntegral_monomial» := P2M_GroundTheory_Heights__Heights_TheoremB_flagIntegral_monomial_f668a30348a0
