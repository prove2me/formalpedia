-- Prove2me | Theorems.hex_a5.hex_1b.Thm_PositivityTheory_ThKEnd_Orth_orthIso_of
-- name    : PositivityTheory.ThKEnd.Orth.orthIso_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:02:00.573422+00:00
-- url     : https://prove2.me/theorems/a51b8c1f-943b-5355-86bb-4c63a2cb64ab
-- title:
--   Orth: orth Iso of
-- statement:
--   The Orth construction uses the orth Iso of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/SigThConstOf.lean#L43-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/SigThConstOf.lean#L43-L64

import Definitions.hex_e2.hex_c9.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_HodgeTateFromSandwich
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_85.hex_24.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsFull
import Definitions.hex_14.hex_8e.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_SigThConstOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst

theorem PositivityTheory.ThKEnd.Orth.orthIso_of (hB : ThetaBasic) (hP : TriplePair) (hW : WeilConv) (hD : DomSoU) (hF : SoFin) (hS : PolSch) (hN : GoodNe)
    (h1 : SigRapid) (h2 : SigThConst) (h3 : ThZero) (h4 : ThPerp) : OrthIso := by sorry
