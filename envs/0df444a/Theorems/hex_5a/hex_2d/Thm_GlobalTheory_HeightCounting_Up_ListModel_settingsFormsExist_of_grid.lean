-- Prove2me | Theorems.hex_5a.hex_2d.Thm_GlobalTheory_HeightCounting_Up_ListModel_settingsFormsExist_of_grid
-- name    : GlobalTheory.HeightCounting.Up.ListModel.settingsFormsExist_of_grid
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:19:26.589312+00:00
-- url     : https://prove2.me/theorems/5a2d509a-e2ee-5cda-92f9-6fc9885a168a
-- title:
--   List Model: settings Forms Exist of grid
-- statement:
--   The List Model construction uses the settings Forms Exist of grid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonemptyGrid.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonemptyGrid.lean#L74-L75

import Mathlib
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistOfGrid
import Definitions.hex_4b.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyGrid
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_72.hex_e9.Thm_GlobalTheory_HeightCounting_Up_GridModel_settingsFormsExist_of_grid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.ListModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.Links NumberField IsDedekindDomain GlobalTheory.ChiGrid GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
variable (hL : GlobalTheory.Published.LocalLanglandsGL) (cDep : ℝ)
open GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.GroupRetwisting

theorem GlobalTheory.HeightCounting.Up.ListModel.settingsFormsExist_of_grid : SettingsFormsExistList hL cDep → SettingsFormsExist hL := by sorry
