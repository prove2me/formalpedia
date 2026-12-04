-- Prove2me | Theorems.hex_76.hex_ac.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_Emb_cases
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.Emb.cases
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:54:11.761204+00:00
-- url     : https://prove2.me/theorems/76ac483d-74ce-5319-b738-1448f5c5683f
-- title:
--   Emb: cases
-- statement:
--   The Emb construction uses the cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ParZero.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ParZero.lean#L33-L33

import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
import Definitions.hex_1b.hex_f9.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ParZero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases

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

theorem PositivityTheory.ThKG.CayleyTransformDarboux.Emb.cases (m : Emb R S R₁ S₁) (a : Ix R S) : (a = .inl m.i ∨ a = .inr m.j) ∨ ∃ b, m.e b = a := by sorry
