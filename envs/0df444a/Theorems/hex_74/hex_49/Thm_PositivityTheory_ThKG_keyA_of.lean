-- Prove2me | Theorems.hex_74.hex_49.Thm_PositivityTheory_ThKG_keyA_of
-- name    : PositivityTheory.ThKG.keyA_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:13.977828+00:00
-- url     : https://prove2.me/theorems/7449ae25-30f6-5131-af1f-b5020eda157d
-- title:
--   Th KG: key A of
-- statement:
--   The Th KG construction uses the key A of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/KeyAOf.lean#L88-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/KeyAOf.lean#L88-L126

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

theorem PositivityTheory.ThKG.keyA_of (h0 : EvZero) (hc : EvCone) (hs : StabEx) (c0 : CTSmallZero) (c1 : CTBigCone) (hl : LocA') (hL : LeviEx)
    (hA : AnAll) (hM : MatchEx) : ∃ e₁ e₂ s, KeyA e₁ e₂ s := by sorry
