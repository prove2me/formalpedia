-- Prove2me | Theorems.hex_a8.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_fderiv2_logPot_2b1c8b35cbcc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_fderiv2_logPot_2b1c8b35cbcc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:30.242029+00:00
-- url     : https://prove2.me/theorems/a85c4675-13c4-51a6-b87b-e1d7eee67439
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS fderiv2 log Pot 2b1c8b35cbcc: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS fderiv2 log Pot 2b1c8b35cbcc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS fderiv2 log Pot 2b1c8b35cbcc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS fderiv2 log Pot 2b1c8b35cbcc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjective.lean#L225-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjective.lean#L225-L238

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_fderiv2_logPot_2b1c8b35cbcc (z a b : Fin N → ℂ) :
    fderiv ℝ (fderiv ℝ logPot) z a b = (1 + normSqSum z)⁻¹ * dNormSqSum a b -
      ((1 + normSqSum z) ^ 2)⁻¹ * dNormSqSum z a * dNormSqSum z b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFS».«fderiv2_logPot» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_fderiv2_logPot_2b1c8b35cbcc
