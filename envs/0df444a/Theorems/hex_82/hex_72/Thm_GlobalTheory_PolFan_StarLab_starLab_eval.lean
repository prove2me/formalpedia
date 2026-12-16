-- Prove2me | Theorems.hex_82.hex_72.Thm_GlobalTheory_PolFan_StarLab_starLab_eval
-- name    : GlobalTheory.PolFan.StarLab.starLab_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:45:17.692614+00:00
-- url     : https://prove2.me/theorems/8272d86a-736f-50e7-a134-b22707715193
-- title:
--   Star Lab: star Lab eval
-- statement:
--   The Star Lab construction uses the star Lab eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarLabEvalZOfEqOne.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarLabEvalZOfEqOne.lean#L55-L60

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntLinearFormCuttingSubcell
import Definitions.hex_04.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarLabEvalZOfEqOne
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarLab
variable {O : Type} [CommRing O]
open Classical

theorem GlobalTheory.PolFan.StarLab.starLab_eval (lab w : InvFun O) {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
    [Module.Projective O X] (B : X → X → ℝ) :
    (starLab lab w).eval X B = if IsCentreRay w X B then -1 else Real.exp (lab.eval X B) - 1 := by sorry
