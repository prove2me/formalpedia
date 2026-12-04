-- Prove2me | Theorems.hex_a4.hex_a9.Thm_PositivityTheory_ThKG_Leaves_below
-- name    : PositivityTheory.ThKG.Leaves.below
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:30:22.088486+00:00
-- url     : https://prove2.me/theorems/a4a957a6-4b9d-52e4-9a39-c4cd7fec17a0
-- title:
--   Leaves: below
-- statement:
--   The Leaves construction uses the below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/CtSmallCone.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/CtSmallCone.lean#L169-L172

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
variable {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem PositivityTheory.ThKG.Leaves.below (n : ℕ) : Below n := by sorry
