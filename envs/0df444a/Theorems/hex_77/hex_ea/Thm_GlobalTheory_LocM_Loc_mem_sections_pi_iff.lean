-- Prove2me | Theorems.hex_77.hex_ea.Thm_GlobalTheory_LocM_Loc_mem_sections_pi_iff
-- name    : GlobalTheory.LocM.Loc.mem_sections_pi_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:34:35.224033+00:00
-- url     : https://prove2.me/theorems/77eaf0c4-e244-5ad8-951a-85494f5ffc4e
-- title:
--   Loc: mem sections pi iff
-- statement:
--   The Loc construction uses the mem sections pi iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L499-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L499-L501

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

theorem GlobalTheory.LocM.Loc.mem_sections_pi_iff {Z : (Loc.pi L).Mdl} (F : (Loc.pi L).Sh Z) (f : (Loc.pi L).Sec F) :
    f ∈ (Loc.pi L).H0 F ↔ ∀ v, f v ∈ (L v).H0 (F v) := by sorry
