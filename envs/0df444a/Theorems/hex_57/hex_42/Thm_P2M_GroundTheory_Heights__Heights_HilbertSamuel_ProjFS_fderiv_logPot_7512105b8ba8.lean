-- Prove2me | Theorems.hex_57.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_fderiv_logPot_7512105b8ba8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_fderiv_logPot_7512105b8ba8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:28.345369+00:00
-- url     : https://prove2.me/theorems/5742f97b-be01-5624-8844-210694d97c17
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS fderiv log Pot 7512105b8ba8: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS fderiv log Pot 7512105b8ba8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS fderiv log Pot 7512105b8ba8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS fderiv log Pot 7512105b8ba8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjective.lean#L215-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjective.lean#L215-L217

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_fderiv_logPot_7512105b8ba8 : fderiv ℝ (logPot (N := N)) = fun y => (1 + normSqSum y)⁻¹ • dNormSqSum y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFS».«fderiv_logPot» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_fderiv_logPot_7512105b8ba8
