-- Prove2me | Theorems.hex_9f.hex_40.Thm_GlobalTheory_LocM_Loc_pi_symLift
-- name    : GlobalTheory.LocM.Loc.pi_symLift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:44:41.437501+00:00
-- url     : https://prove2.me/theorems/9f40c1c2-3295-4443-a3e4-048ef8469dfd
-- title:
--   Loc: pi sym Lift
-- statement:
--   The Loc construction uses the pi sym Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L482-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L482-L484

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

theorem GlobalTheory.LocM.Loc.pi_symLift (v : ι) (y : (L v).Pt (L v).Xm) (La : (Loc.pi L).Unim) (n : ℕ)
    (sg : (L v).At y (La v) n → (L v).Th y (La v) n) :
    (Loc.pi L).SymLift ⟨v, y⟩ La n sg ↔ (L v).SymLift y (La v) n sg := by sorry
