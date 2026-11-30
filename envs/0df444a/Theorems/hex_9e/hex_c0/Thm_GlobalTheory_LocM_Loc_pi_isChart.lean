-- Prove2me | Theorems.hex_9e.hex_c0.Thm_GlobalTheory_LocM_Loc_pi_isChart
-- name    : GlobalTheory.LocM.Loc.pi_isChart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:34:16.197202+00:00
-- url     : https://prove2.me/theorems/9ec074ed-d50c-59be-a0e0-6aa366bebf01
-- title:
--   Loc: pi is Chart
-- statement:
--   The Loc construction uses the pi is Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L462-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L462-L464

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable (L : ι → ModuliIntegralCharts.Loc D r j p)

theorem GlobalTheory.LocM.Loc.pi_isChart {Z : (Loc.pi L).Mdl} (v : ι) (y : (L v).DVP) (e : (L v).Ext y)
    (χ : (L v).Chart (Z v) y e) :
    ModuliIntegralCharts.IsChart (Loc.pi L) (Z := Z) (y := ⟨v, y⟩) (e := e) χ ↔ ModuliIntegralCharts.IsChart (L v) χ := by sorry
