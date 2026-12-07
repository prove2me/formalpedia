-- Prove2me | Theorems.hex_5b.hex_56.Thm_PositivityTheory_ThKF_archimedean_matched_maps_compare
-- name    : PositivityTheory.ThKF.archimedean_matched_maps_compare
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:40:26.843643+00:00
-- url     : https://prove2.me/theorems/5b560f59-6a04-56b9-b934-7ca4791fd188
-- title:
--   Th KF: archimedean matched maps compare
-- statement:
--   The Th KF construction uses the archimedean matched maps compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/ArchimedeanMatchedMapsCompare.lean#L38-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/ArchimedeanMatchedMapsCompare.lean#L38-L62

import Definitions.hex_d7.hex_8f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RealTrans
import Definitions.hex_f4.hex_b1.Def_Development_WeilBound_ThetaLifts_Reductions_JoinDef
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_ThetaLifts_Reductions_ArchimedeanMatchedMapsCompare
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bb.hex_69.Thm_PositivityTheory_ThKF_L2_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem PositivityTheory.ThKF.archimedean_matched_maps_compare (hH : PositivityTheory.ThKR.JoinTri) (hO : ArchOp) (hL : ArchLie) (hQ : ArchUniq) (hC : PolCount)
    {R R₂ : RealMaps F a a'} {Rf : FinMaps F a a'} (m : IsMatched B G X om om' R Rf) (m₂ : IsMatched B G X om om' R₂ Rf) :
    ∃ (e : R.Pi →ₗ[ℂ] R₂.Pi) (c : ℂ), c ≠ 0 ∧ (∀ x ∈ G.M.Pol B.ψ B.emb, e (R.p x) = R₂.p x) ∧
      ∀ x ∈ G.M'.Pol B.ψ B.emb, e (R.p' x) = c • R₂.p' x := by sorry
