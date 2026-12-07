-- Prove2me | Theorems.hex_51.hex_96.Thm_PositivityTheory_ThKR_PMod_nMat_minPar
-- name    : PositivityTheory.ThKR.PMod.nMat_minPar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:38:09.77072+00:00
-- url     : https://prove2.me/theorems/51969db0-f218-51bc-a990-8275b71ec0fc
-- title:
--   PMod: n Mat min Par
-- statement:
--   The PMod construction uses the n Mat min Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelParMod.lean#L217-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelParMod.lean#L217-L228

import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_69.hex_fc.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelAbs
import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_9c.hex_63.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LeHeightOfIsTorusElt
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_b6.hex_87.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelParMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.PMod
open PositivityTheory.ThKR.Sieg (Fr eich scalM msMat)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] tr_RE t2_space_adele_tensor lc_RE sc_RE msMat
attribute [local instance] PositivityTheory.ThKR.PMod.bsMat
attribute [local instance] PositivityTheory.ThKR.PMod.invTwo
variable (σ : E →ₐ[F] E)
variable {σ} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}

theorem PositivityTheory.ThKR.PMod.nMat_minPar (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {k : ℕ} (hk : k ≤ r)
    (x : PositivityTheory.ThKR.Sieg.Heis (fr_k h hJ hW hk).β) :
    ∃ B : Matrix (Fin r) (Fin r) (AF F ⊗[F] E), B.BlockTriangular id ∧
      (fr_k h hJ hW hk).nMat x * adMat F X = adMat F X * B := by sorry
