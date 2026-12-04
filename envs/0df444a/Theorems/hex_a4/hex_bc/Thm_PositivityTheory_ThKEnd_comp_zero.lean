-- Prove2me | Theorems.hex_a4.hex_bc.Thm_PositivityTheory_ThKEnd_comp_zero
-- name    : PositivityTheory.ThKEnd.comp_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:33:50.163694+00:00
-- url     : https://prove2.me/theorems/a4bc307b-3f9c-5081-b7b8-7e617d2e6f8a
-- title:
--   Th KEnd: comp zero
-- statement:
--   The Th KEnd construction uses the comp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L52-L58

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
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}

theorem PositivityTheory.ThKEnd.comp_zero (hI : Iwa) {B : Base F E} {i₀ i₁ r s : ℕ} (hB : B.IsGood σ) (hW : W.IsSkew σ B r s)
    (hH : H'.IsAdapted σ B W W₁ i₀ i₁) {χ : Chr F E} {z : ℝ} {T : UA σ W.J → ℂ} (hT : HasLaw W₁ H' χ z T)
    (hN : ∀ u ∈ unip σ W H', ∀ h, T (u * h) = T h)
    (h0 : ∀ (h₁ : UA σ W₁.J) l, IsLevi H' 1 h₁ l → ∀ k ∈ FinK σ B W, T (l * k) = 0) : T = 0 := by sorry
