-- Prove2me | Theorems.hex_8d.hex_60.Thm_PositivityTheory_ThKEnd_baseB
-- name    : PositivityTheory.ThKEnd.baseB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:06:16.96743+00:00
-- url     : https://prove2.me/theorems/8d60a8ba-1487-5075-95c2-fb3b9fdb4e59
-- title:
--   Th KEnd: base B
-- statement:
--   The Th KEnd construction uses the base B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L115-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L115-L121

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.ThKEnd.baseB (L : Leaves) (hT : IsTriple B G X om om') (hp : G.p = 0) (hq : 1 ≤ G.q) {d₁ : ℕ} {W₁ : Spc F E d₁}
    {H' : Plane E (a + a') d₁} {i₀ i₁ r s : ℕ} (hH : H'.IsAdapted σ B G.W W₁ i₀ i₁) (hW₁ : W₁.IsSkew σ B r s)
    {f : UA σ G.W.J → ℂ} (hf : f ∈ Sig B G om om') (hP : Pure G.W X.α ((a' : ℝ) / 2) f) : f = 0 := by sorry
