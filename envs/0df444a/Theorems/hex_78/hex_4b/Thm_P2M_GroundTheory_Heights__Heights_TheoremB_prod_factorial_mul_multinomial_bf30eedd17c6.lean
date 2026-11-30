-- Prove2me | Theorems.hex_78.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_prod_factorial_mul_multinomial_bf30eedd17c6
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_prod_factorial_mul_multinomial_bf30eedd17c6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:00.193187+00:00
-- url     : https://prove2.me/theorems/784b45c5-77a5-4fe1-b69c-c0ddf517431b
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B prod factorial mul multinomial bf30eedd17c6: P2 M Ground Theory Heights  Heights Theorem B prod factorial mul multinomial bf30eedd17c6
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B prod factorial mul multinomial bf30eedd17c6 construction uses the P2 M Ground Theory Heights  Heights Theorem B prod factorial mul multinomial bf30eedd17c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCFlPos.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCFlPos.lean#L54-L61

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_prod_factorial_mul_multinomial_bf30eedd17c6 {σ : Type*} (m : σ →₀ ℕ) :
    (m.prod (fun _ e => (e.factorial : ℚ))) * (m.multinomial : ℚ) =
      ((m.sum fun _ e => e).factorial : ℚ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«prod_factorial_mul_multinomial» := P2M_GroundTheory_Heights__Heights_TheoremB_prod_factorial_mul_multinomial_bf30eedd17c6
