-- Prove2me | Theorems.hex_5b.hex_8f.Thm_PositivityTheory_ThKEnd_diff_data
-- name    : PositivityTheory.ThKEnd.diff_data
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:40:21.856057+00:00
-- url     : https://prove2.me/theorems/5b8ff24a-127d-5de1-9cbf-7c8ae347378e
-- title:
--   Th KEnd: diff data
-- statement:
--   The Th KEnd construction uses the diff data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L163-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L163-L180

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem PositivityTheory.ThKEnd.diff_data (L : Leaves) (hS : SplitEx) (hM : MatchEx) {R : RealMaps F a a'} {Rf : FinMaps F a a'}
    (hm : IsMatched B G X om om' R Rf) {d₁ : ℕ} {W₁ : Spc F E d₁} {H' : Plane E (a + a') d₁} {i₀ i₁ : ℕ}
    (hH : H'.IsAdapted σ B G.W W₁ i₀ i₁) (c : ℂ) {Φ Φ'} (hΦ' : Φ' ∈ G.M'.So B.ψ B.τ₁) (hP : PolMatch B G X R Rf Φ Φ') :
    G.M.I om Φ - c • G.M'.I om' Φ' ∈ Sig B G om om' ∧ ∃ fa fb fa' fb', Split2 W₁ H' X (G.M.I om Φ) fa fb ∧
      Split2 W₁ H' X (G.M'.I om' Φ') fa' fb' ∧ Split2 W₁ H' X (G.M.I om Φ - c • G.M'.I om' Φ') (fa - c • fa') (fb - c • fb') := by sorry
