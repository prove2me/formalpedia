-- Prove2me | Theorems.hex_c4.hex_a4.Thm_GlobalTheory_ThK_Dbl_TC_boxL_ker
-- name    : GlobalTheory.ThK.Dbl.TC.boxL_ker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:40:40.598478+00:00
-- url     : https://prove2.me/theorems/c4a4a8a3-7d40-5d7e-9fe8-5de7d23f4e7e
-- title:
--   TC: box L ker
-- statement:
--   The TC construction uses the box L ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConstLoc.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConstLoc.lean#L22-L32

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_a4.hex_c8.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

theorem GlobalTheory.ThK.Dbl.TC.boxL_ker : LinearMap.ker (boxL (A := A) (B := B)) = ⊥ := by sorry
