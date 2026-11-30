-- Prove2me | Theorems.hex_6b.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_totSum_lineF_d83b652b31ed
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_totSum_lineF_d83b652b31ed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:55:40.160965+00:00
-- url     : https://prove2.me/theorems/6b9de97f-da64-5130-89f6-1b5a9eb7f3d0
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B Height Evaluation tot Sum line F d83b652b31ed: P2 M Ground Theory Heights  Heights Theorem B Height Evaluation tot Sum line F d83b652b31ed
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B Height Evaluation tot Sum line F d83b652b31ed construction uses the P2 M Ground Theory Heights  Heights Theorem B Height Evaluation tot Sum line F d83b652b31ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/TotSumLineF.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/TotSumLineF.lean#L21-L27

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_1a.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShOfPower
import Definitions.hex_38.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotOfPower
import Definitions.hex_ff.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_TotSumLineF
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
open MvPolynomial Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_totSum_lineF_d83b652b31ed (d : IndexData) (u : Idx d → ℚ) :
    (totSum d (lineF d u) : ℝ) = -((d.D : ℝ) + 1) * (degAt d u : ℝ) *
      ∑ τ : Fin d.f, ∑ i : Fin d.N, (u (τ, i) : ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«HeightEvaluation».«totSum_lineF» := P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_totSum_lineF_d83b652b31ed
