-- Prove2me | Theorems.hex_9b.hex_13.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_levi_cut_self_cb5949c56104
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_levi_cut_self_cb5949c56104
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:58:12.017388+00:00
-- url     : https://prove2.me/theorems/9b13310b-608e-502e-b3c3-445845c1c658
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Regular levi cut self cb5949c56104: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Regular levi cut self cb5949c5
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Regular levi cut self cb5949c56104 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Regular levi cut self cb5949c56104 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/IsOpenKappaOpenNeighbourhood.lean#L496-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/IsOpenKappaOpenNeighbourhood.lean#L496-L500

import Mathlib
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular
open MeasureTheory Metric Filter Topology Matrix
open scoped ContDiff
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.A (polyMax Mollifier molli regMax coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot IsCompatChart maMeasure)
noncomputable section
variable {D : ℕ} {X : Type*} [TopologicalSpace X]
open ReciprocityTheory.AnForm.M

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_levi_cut_self_cb5949c56104 (y w : Fin 1 → ℂ) :
    levi (fun y : Fin 1 → ℂ => cutG (‖y 0‖ ^ 2)) y w =
      (cutoffSecondDeriv (‖y 0‖ ^ 2) * ‖y 0‖ ^ 2 + cutoffDeriv (‖y 0‖ ^ 2)) * ‖w 0‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Regular».«levi_cut_self» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_levi_cut_self_cb5949c56104
