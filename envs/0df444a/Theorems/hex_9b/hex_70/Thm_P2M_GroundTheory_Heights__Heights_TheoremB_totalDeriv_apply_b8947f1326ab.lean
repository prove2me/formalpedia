-- Prove2me | Theorems.hex_9b.hex_70.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_apply_b8947f1326ab
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_apply_b8947f1326ab
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:52:37.746695+00:00
-- url     : https://prove2.me/theorems/9b70cba5-482e-4dff-ac8a-8b835f0055e8
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B total Deriv apply b8947f1326ab: P2 M Ground Theory Heights  Heights Theorem B total Deriv apply b8947f1326ab
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B total Deriv apply b8947f1326ab construction uses the P2 M Ground Theory Heights  Heights Theorem B total Deriv apply b8947f1326ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotFormula.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotFormula.lean#L23-L26

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_fb.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotFormula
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_apply_b8947f1326ab (d : IndexData) (τ : Fin d.f) (G : XPoly d) :
    totalDeriv d τ G = ∑ i : Fin d.N, pderiv (τ, i) G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«totalDeriv_apply» := P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_apply_b8947f1326ab
