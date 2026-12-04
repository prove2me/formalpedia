-- Prove2me | Theorems.hex_84.hex_61.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_Emb_transpose_mulVec_y_eq_zero
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.Emb.transpose_mulVec_y_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:13:44.448421+00:00
-- url     : https://prove2.me/theorems/84615693-81b4-54ad-b48f-faa0791fd871
-- title:
--   Emb: transpose mul Vec y eq zero
-- statement:
--   The Emb construction uses the transpose mul Vec y eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/EmbeddingTransposeVectorZero.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/EmbeddingTransposeVectorZero.lean#L120-L121

import Definitions.hex_97.hex_7b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_PiInfUnitNe
import Definitions.hex_80.hex_2c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_EmbeddingTransposeVectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open FockH1Action (Mat Ix sameBlock posC)
open Formalism.BasicNotions.TH (upq Jm)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {R S R₁ S₁ : ℕ}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.Emb.transpose_mulVec_y_eq_zero (m : Emb R S R₁ S₁) : m.Pᵀ *ᵥ m.y = 0 := by sorry
