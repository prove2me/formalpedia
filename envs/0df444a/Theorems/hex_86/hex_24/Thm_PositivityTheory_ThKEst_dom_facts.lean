-- Prove2me | Theorems.hex_86.hex_24.Thm_PositivityTheory_ThKEst_dom_facts
-- name    : PositivityTheory.ThKEst.dom_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:41:23.147161+00:00
-- url     : https://prove2.me/theorems/86245ce0-70ba-52e0-b3f8-27e8b3f57da0
-- title:
--   Th KEst: dom facts
-- statement:
--   The Th KEst construction uses the dom facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/ThickFrames.lean#L50-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/ThickFrames.lean#L50-L93

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}

theorem PositivityTheory.ThKEst.dom_facts (hB : ThetaBasic) (hp : IsPair B M χX χW om r s r' s') {𝓕} (hD : Dom M om 𝓕) {φ} (hφ : φ ∈ 𝓕)
    (hsb : φ ∈ SB _) :
    (∀ f : SInf F (Fin n × Fin d), M.Conv om (pureA F f φ) ∧
      ∃ (C : ℝ) (k : ℕ), ∀ h, ∫ g in M.dom, ‖theta om (pureA F f φ) g h‖ ∂M.μ ≤ C * (ht h : ℝ) ^ k) ∧
    ∀ h, Continuous fun f : SInf F (Fin n × Fin d) => M.I om (pureA F f φ) h := by sorry
