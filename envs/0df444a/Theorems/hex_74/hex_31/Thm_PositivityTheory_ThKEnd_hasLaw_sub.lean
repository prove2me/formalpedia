-- Prove2me | Theorems.hex_74.hex_31.Thm_PositivityTheory_ThKEnd_hasLaw_sub
-- name    : PositivityTheory.ThKEnd.hasLaw_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:27:40.266394+00:00
-- url     : https://prove2.me/theorems/7431025f-db23-56d0-972e-25aa6042a98c
-- title:
--   Th KEnd: has Law sub
-- statement:
--   The Th KEnd construction uses the has Law sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L41-L43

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

theorem PositivityTheory.ThKEnd.hasLaw_sub {χ : Chr F E} {z : ℝ} {T T' : UA σ W.J → ℂ} (h : HasLaw W₁ H' χ z T) (h' : HasLaw W₁ H' χ z T') (c : ℂ) :
    HasLaw W₁ H' χ z (T - c • T') := by sorry
