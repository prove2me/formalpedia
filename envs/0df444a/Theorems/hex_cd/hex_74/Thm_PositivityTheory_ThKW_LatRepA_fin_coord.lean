-- Prove2me | Theorems.hex_cd.hex_74.Thm_PositivityTheory_ThKW_LatRepA_fin_coord
-- name    : PositivityTheory.ThKW.LatRepA.fin_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:00:02.904619+00:00
-- url     : https://prove2.me/theorems/cd74f979-60f3-5e45-966e-e4c4fa03be50
-- title:
--   Lat Rep A: fin coord
-- statement:
--   The Lat Rep A construction uses the fin coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LatRepA.lean#L225-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LatRepA.lean#L225-L230

import Definitions.hex_dc.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_GoodLat
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_a9.hex_3d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepA
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW
open PositivityTheory.ThKW.LatRepA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}
set_option linter.unusedSectionVars false

theorem PositivityTheory.ThKW.LatRepA.fin_coord {l : Matrix (Fin nT) (Fin nS) E →ₗ[F] F} {u : WOF F E nS nT} (hu : u.map (infPartF F E) = 0) :
    coordM (AF F) l u = pairA F 0 (coordM (AF F) l u).2 := by sorry
