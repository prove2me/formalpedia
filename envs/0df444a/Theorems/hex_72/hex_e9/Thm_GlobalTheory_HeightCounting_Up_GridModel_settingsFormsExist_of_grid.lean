-- Prove2me | Theorems.hex_72.hex_e9.Thm_GlobalTheory_HeightCounting_Up_GridModel_settingsFormsExist_of_grid
-- name    : GlobalTheory.HeightCounting.Up.GridModel.settingsFormsExist_of_grid
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:03:27.731597+00:00
-- url     : https://prove2.me/theorems/72e99379-b041-5e60-b181-7ce609513b73
-- title:
--   Grid Model: settings Forms Exist of grid
-- statement:
--   The Grid Model construction uses the settings Forms Exist of grid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SettingsFormsExistOfGrid.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SettingsFormsExistOfGrid.lean#L79-L80

import Mathlib
import Definitions.hex_5d.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistGrid
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyGridDataIff
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistOfGrid
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.GridModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.Links NumberField IsDedekindDomain GlobalTheory.ChiGrid GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (hL : GlobalTheory.Published.LocalLanglandsGL)
open GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.GroupRetwisting

theorem GlobalTheory.HeightCounting.Up.GridModel.settingsFormsExist_of_grid : SettingsFormsExistGrid hL → SettingsFormsExist hL := by sorry
