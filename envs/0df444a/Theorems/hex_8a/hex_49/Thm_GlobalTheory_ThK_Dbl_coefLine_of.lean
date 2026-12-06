-- Prove2me | Theorems.hex_8a.hex_49.Thm_GlobalTheory_ThK_Dbl_coefLine_of
-- name    : GlobalTheory.ThK.Dbl.coefLine_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:41:46.123048+00:00
-- url     : https://prove2.me/theorems/8a491176-f571-514d-a233-495cb49db714
-- title:
--   Dbl: coef Line of
-- statement:
--   The Dbl construction uses the coef Line of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CoefLine.lean#L13-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CoefLine.lean#L13-L61

import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_e7.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NonZero
import Definitions.hex_18.hex_a8.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CoefLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)

theorem GlobalTheory.ThK.Dbl.coefLine_of (hS : SWFull) (hX : BoxSec) (hW : DblW) (hH : HgtEx) (hT : HgtInt) (hK : Stab2Cpt) (hC : CptAll)
    (hR : PairsStable) (hM : MatchEx) (hB : ThetaBasic) (hI : PositivityTheory.ThKF.ICont) (hP : PolSch) : CoefLine := by sorry
