-- Prove2me | Theorems.hex_b7.hex_c4.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_Emb_h_s
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.Emb.h_s
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:13:43.056365+00:00
-- url     : https://prove2.me/theorems/b7c4b7b4-740c-5fd1-9a7b-e5e6fe50795e
-- title:
--   Emb: h s
-- statement:
--   The Emb construction uses the h s property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ParZero.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ParZero.lean#L31-L31

import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
import Definitions.hex_1b.hex_f9.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ParZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {R S R₁ S₁ : ℕ}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.Emb.h_s (m : Emb R S R₁ S₁) {a} (h : a = .inl m.i ∨ a = .inr m.j) : m.h a = m.ε := by sorry
