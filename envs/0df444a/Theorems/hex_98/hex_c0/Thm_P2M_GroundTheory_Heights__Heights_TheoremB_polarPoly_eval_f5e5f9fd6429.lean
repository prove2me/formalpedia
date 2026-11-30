-- Prove2me | Theorems.hex_98.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_polarPoly_eval_f5e5f9fd6429
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_polarPoly_eval_f5e5f9fd6429
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:53:52.766854+00:00
-- url     : https://prove2.me/theorems/98c0ec2c-b52c-4426-a1e3-c5e354bac24e
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B polar Poly eval f5e5f9fd6429: P2 M Ground Theory Heights  Heights Theorem B polar Poly eval f5e5f9fd6429
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B polar Poly eval f5e5f9fd6429 construction uses the P2 M Ground Theory Heights  Heights Theorem B polar Poly eval f5e5f9fd6429 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDegPolyEvalX.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDegPolyEvalX.lean#L11-L29

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_1c.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDegPolyEvalX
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_polarPoly_eval_f5e5f9fd6429 {σ R : Type*} [CommRing R] [Fintype σ]
    (Φ : MvPolynomial σ R →ₗ[R] R) (n : ℕ) (u : σ → R) :
    eval u (polarPoly Φ n) = Φ ((-∑ v : σ, C (u v) * X v) ^ n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«polarPoly_eval» := P2M_GroundTheory_Heights__Heights_TheoremB_polarPoly_eval_f5e5f9fd6429
