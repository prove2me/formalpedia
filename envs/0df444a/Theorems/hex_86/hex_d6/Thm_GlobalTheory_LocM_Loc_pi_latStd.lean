-- Prove2me | Theorems.hex_86.hex_d6.Thm_GlobalTheory_LocM_Loc_pi_latStd
-- name    : GlobalTheory.LocM.Loc.pi_latStd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:36:27.316594+00:00
-- url     : https://prove2.me/theorems/86d61ac5-0f68-50b9-84a7-930a19aa28c4
-- title:
--   Loc: pi lat Std
-- statement:
--   The Loc construction uses the pi lat Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L479-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L479-L480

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

theorem GlobalTheory.LocM.Loc.pi_latStd (n : ℕ) (v : ι) :
    (Loc.pi L).latStd n v = (L v).latStd n := by sorry

attribute [defeq] GlobalTheory.LocM.Loc.pi_latStd
