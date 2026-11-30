-- Prove2me | Theorems.hex_5e.hex_50.Thm_GlobalTheory_LocM_Loc_pi_isHTBlowup
-- name    : GlobalTheory.LocM.Loc.pi_isHTBlowup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:34:20.837327+00:00
-- url     : https://prove2.me/theorems/5e50dd8e-9848-5c4b-a624-5dd15304b86a
-- title:
--   Loc: pi is HTBlowup
-- statement:
--   The Loc construction uses the pi is HTBlowup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L493-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L493-L494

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

theorem GlobalTheory.LocM.Loc.pi_isHTBlowup (Z' Z : (Loc.pi L).Mdl) :
    (Loc.pi L).IsHTBlowup Z' Z ↔ ∀ v, (L v).IsHTBlowup (Z' v) (Z v) := by sorry
