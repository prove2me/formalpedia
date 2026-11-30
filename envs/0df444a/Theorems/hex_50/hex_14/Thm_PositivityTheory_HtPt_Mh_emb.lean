-- Prove2me | Theorems.hex_50.hex_14.Thm_PositivityTheory_HtPt_Mh_emb
-- name    : PositivityTheory.HtPt.Mh.emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:49:17.30313+00:00
-- url     : https://prove2.me/theorems/501439d2-8989-5d36-b602-0ad899db0f32
-- title:
--   Mh: emb
-- statement:
--   The Mh construction uses the emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsDenOfOpen.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsDenOfOpen.lean#L10-L13

import Mathlib
import Definitions.hex_7b.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhBase
import Definitions.hex_ec.hex_4f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDenOfOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mh

theorem PositivityTheory.HtPt.Mh.emb : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T), ∃! j : Γ.G.left ⟶ Spec (CommRingCat.of (Γ.btOrder ⊤)), Γ.IsEmb (Γ.btOrder ⊤) j := by sorry
