-- Prove2me | Theorems.hex_89.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_7088fcbdfd01
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_7088fcbdfd01
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:29.082225+00:00
-- url     : https://prove2.me/theorems/894b9ff5-acee-5c51-95b2-8fbca30f1e81
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS hess C log Pot 7088fcbdfd01: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS hess C log Pot 7088fcbdfd01
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS hess C log Pot 7088fcbdfd01 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS hess C log Pot 7088fcbdfd01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjective.lean#L245-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjective.lean#L245-L256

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_7088fcbdfd01 (z : Fin N → ℂ) :
    hessC logPot z = (((1 + normSqSum z)⁻¹ : ℝ) : ℂ) •
      (1 - (((1 + normSqSum z)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec (star z) z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFS».«hessC_logPot» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_7088fcbdfd01
