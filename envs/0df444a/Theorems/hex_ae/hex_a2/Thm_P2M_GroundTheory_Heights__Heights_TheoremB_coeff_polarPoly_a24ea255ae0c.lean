-- Prove2me | Theorems.hex_ae.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_coeff_polarPoly_a24ea255ae0c
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_coeff_polarPoly_a24ea255ae0c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:54:04.097798+00:00
-- url     : https://prove2.me/theorems/aea2f3b9-4ba1-59b8-9aa9-a85275958abb
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B coeff polar Poly a24ea255ae0c: P2 M Ground Theory Heights  Heights Theorem B coeff polar Poly a24ea255ae0c
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B coeff polar Poly a24ea255ae0c construction uses the P2 M Ground Theory Heights  Heights Theorem B coeff polar Poly a24ea255ae0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCFlPos.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCFlPos.lean#L12-L21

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_coeff_polarPoly_a24ea255ae0c {σ R : Type*} [CommRing R] [Fintype σ] (Φ : MvPolynomial σ R →ₗ[R] R)
    (n : ℕ) (m : σ →₀ ℕ) : coeff m (polarPoly Φ n) = Φ (coeff m ((-outerDot σ R) ^ n)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«coeff_polarPoly» := P2M_GroundTheory_Heights__Heights_TheoremB_coeff_polarPoly_a24ea255ae0c
