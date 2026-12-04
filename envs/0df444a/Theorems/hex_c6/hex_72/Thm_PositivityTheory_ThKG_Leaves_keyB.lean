-- Prove2me | Theorems.hex_c6.hex_72.Thm_PositivityTheory_ThKG_Leaves_keyB
-- name    : PositivityTheory.ThKG.Leaves.keyB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:30:22.063154+00:00
-- url     : https://prove2.me/theorems/c672f1bd-c387-587c-935d-55eadca5438b
-- title:
--   Leaves: key B
-- statement:
--   The Leaves construction uses the key B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/CtSmallCone.lean#L45-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/CtSmallCone.lean#L45-L45

import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
import Definitions.hex_89.hex_d1.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_CtSmallCone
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
open PositivityTheory.ThKG.Leaves
variable (L : Leaves)
include L

theorem PositivityTheory.ThKG.Leaves.keyB : ∃ e₁ e₂ s, KeyB e₁ e₂ s := by sorry
