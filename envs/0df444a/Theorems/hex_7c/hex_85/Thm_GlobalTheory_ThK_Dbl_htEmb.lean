-- Prove2me | Theorems.hex_7c.hex_85.Thm_GlobalTheory_ThK_Dbl_htEmb
-- name    : GlobalTheory.ThK.Dbl.htEmb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:41:15.920514+00:00
-- url     : https://prove2.me/theorems/7c85edad-b0f3-5e8b-a306-a5cb5d0eef26
-- title:
--   Dbl: ht Emb
-- statement:
--   The Dbl construction uses the ht Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HeightGLLe.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HeightGLLe.lean#L86-L88

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_fa.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HeightGLLe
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
open Matrix

theorem GlobalTheory.ThK.Dbl.htEmb : HtEmb := by sorry
