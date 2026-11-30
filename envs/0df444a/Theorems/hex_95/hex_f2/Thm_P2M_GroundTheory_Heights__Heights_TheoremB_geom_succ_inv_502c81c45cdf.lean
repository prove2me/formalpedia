-- Prove2me | Theorems.hex_95.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_geom_succ_inv_502c81c45cdf
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_geom_succ_inv_502c81c45cdf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:53:49.608614+00:00
-- url     : https://prove2.me/theorems/95f20a29-309f-51e3-9613-5a70bb6b0bc7
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B geom succ inv 502c81c45cdf: P2 M Ground Theory Heights  Heights Theorem B geom succ inv 502c81c45cdf
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B geom succ inv 502c81c45cdf construction uses the P2 M Ground Theory Heights  Heights Theorem B geom succ inv 502c81c45cdf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PKaPBound.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PKaPBound.lean#L22-L37

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_ae.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PKaPBound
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_geom_succ_inv_502c81c45cdf (p : ℕ) (hp : 2 ≤ p) :
    HasSum (fun n : ℕ => ((p : ℝ) ^ (n + 1))⁻¹) (1 / ((p : ℝ) - 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«geom_succ_inv» := P2M_GroundTheory_Heights__Heights_TheoremB_geom_succ_inv_502c81c45cdf
