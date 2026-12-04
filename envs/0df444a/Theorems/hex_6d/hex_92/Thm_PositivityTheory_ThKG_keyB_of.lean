-- Prove2me | Theorems.hex_6d.hex_92.Thm_PositivityTheory_ThKG_keyB_of
-- name    : PositivityTheory.ThKG.keyB_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:07.910487+00:00
-- url     : https://prove2.me/theorems/6d9249f6-1302-53d1-a7b7-01472aa84176
-- title:
--   Th KG: key B of
-- statement:
--   The Th KG construction uses the key B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/KeyAOf.lean#L37-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/KeyAOf.lean#L37-L70

import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)

theorem PositivityTheory.ThKG.keyB_of (h0 : EvZero) (hc : EvCone) (hs : StabEx) (c0 : CTBigZero) (c1 : CTSmallCone) (hl : LocB') (hL : LeviEx) :
    ∃ e₁ e₂ s, KeyB e₁ e₂ s := by sorry
