-- Prove2me | Theorems.hex_a0.hex_60.Thm_PositivityTheory_ThKEnd_sumB
-- name    : PositivityTheory.ThKEnd.sumB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:05:29.423417+00:00
-- url     : https://prove2.me/theorems/a060ea83-8028-513d-8b5a-887235acf02d
-- title:
--   Th KEnd: sum B
-- statement:
--   The Th KEnd construction uses the sum B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L144-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L144-L161

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem PositivityTheory.ThKEnd.sumB (L : Leaves) (hB : TowerB) (B : Base F E) (X : Chars F E) (p : ℕ) : ∀ (a a' : ℕ) (G : Geo σ a a') om om',
    IsTriple B G X om om' → G.p = p → 1 ≤ G.q → ∀ f ∈ Sig B G om om', Pure G.W X.α ((a' : ℝ) / 2) f → f = 0 := by sorry
