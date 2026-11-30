-- Prove2me | Theorems.hex_99.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_eq_chernCoeff_470bef26efde
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_eq_chernCoeff_470bef26efde
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:20:26.237359+00:00
-- url     : https://prove2.me/theorems/99799b41-a24c-5853-9241-afdef17991e3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS hess C log Pot eq chern Coeff 470bef26efde: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS hess C log Pot eq chern Coeff 470bef26
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS hess C log Pot eq chern Coeff 470bef26efde construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS hess C log Pot eq chern Coeff 470bef26efde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjective.lean#L258-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjective.lean#L258-L265

import Mathlib
import Definitions.hex_17.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanObjects
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
  GroundTheory.Heights₂.Heights.CP
open scoped ComplexConjugate ENNReal ContDiff Matrix
noncomputable section
variable {N : ℕ}
open ProjFS
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFS

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_eq_chernCoeff_470bef26efde (i : Fin (N + 1)) (z : Fin N → ℂ) :
    hessC logPot z = ((2 * Real.pi : ℝ) : ℂ) • chernCoeff i z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFS».«hessC_logPot_eq_chernCoeff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_eq_chernCoeff_470bef26efde
