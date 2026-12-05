-- Prove2me | Theorems.hex_5a.hex_d6.Thm_PositivityTheory_ThKEnd_Two_uni_map
-- name    : PositivityTheory.ThKEnd.Two.uni_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:47:02.482499+00:00
-- url     : https://prove2.me/theorems/5ad6a9e3-e029-54b0-aa0d-49349a98e05a
-- title:
--   Two: uni map
-- statement:
--   The Two construction uses the uni map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/SpanPairIff.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/SpanPairIff.lean#L25-L29

import Definitions.hex_00.hex_43.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_Emb2DiaMulVecIncVY
import Definitions.hex_4d.hex_8a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_AeFacts
import Definitions.hex_8b.hex_13.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SpanPairIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_20.hex_df.Thm_PositivityTheory_ThKEnd_Two_Dual_map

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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix MatrixGroups Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
open GlobalTheory.Eis.Conv (halfE)

theorem PositivityTheory.ThKEnd.Two.uni_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ξ : R) :
    uni (.ofAdd (f ξ)) = Matrix.SpecialLinearGroup.map f (uni (.ofAdd ξ)) := by sorry
