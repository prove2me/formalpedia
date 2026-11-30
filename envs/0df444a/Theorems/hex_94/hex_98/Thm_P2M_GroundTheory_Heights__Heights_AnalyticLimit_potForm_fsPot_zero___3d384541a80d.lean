-- Prove2me | Theorems.hex_94.hex_98.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_potForm_fsPot_zero___3d384541a80d
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_potForm_fsPot_zero___3d384541a80d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:30:20.817128+00:00
-- url     : https://prove2.me/theorems/94980ef4-aed0-55f5-b703-ebf2ae50a7c7
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit pot Form fs Pot zero   3d384541a80d: P2 M Ground Theory Heights  Heights Analytic Limit pot Form fs Pot zero   3d384541a80d
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit pot Form fs Pot zero   3d384541a80d construction uses the P2 M Ground Theory Heights  Heights Analytic Limit pot Form fs Pot zero   3d384541a80d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StTailLogOfMass.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StTailLogOfMass.lean#L32-L34

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_46.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergySum
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_e6.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailShift
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Theorems.hex_5d.hex_c7.Thm_ReciprocityTheory_AnForm_M_PLC_locDens_congr_phi
import Theorems.hex_6f.hex_95.Thm_ReciprocityTheory_AnForm_M_PLC_mInt_congr_phi
import Theorems.hex_30.hex_7a.Thm_ReciprocityTheory_AnForm_M_projLine_isPlurisubharmonic
import Theorems.hex_67.hex_ae.Thm_ReciprocityTheory_AnForm_M_projLine_isSmoothPotential
import Theorems.hex_56.hex_86.Thm_ReciprocityTheory_AnForm_M_projectiveLine_fubiniStudy_mass_one
import Theorems.hex_c1.hex_b3.Thm_ReciprocityTheory_AnForm_fsDens_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens)
noncomputable section
open ReciprocityTheory.AnForm (fsDens fsDens_pos levi)
open ReciprocityTheory.AnForm.M (p1 fsPot projLine_isSmoothPotential projLine_isPlurisubharmonic projectiveLine_fubiniStudy_mass_one)
open ReciprocityTheory.AnForm.M.PLC (locDens_congr_phi mInt_congr_phi)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_potForm_fsPot_zero___3d384541a80d (i : Fin 1) (a b : OnePoint ℂ) :
    ((fun _ : Fin 1 => potForm fsPot fun _ => (0 : ℝ)) i).φ a b = ((fun _ : Fin 1 => fsPot) i).φ a b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«potForm_fsPot_zero_φ» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_potForm_fsPot_zero___3d384541a80d
