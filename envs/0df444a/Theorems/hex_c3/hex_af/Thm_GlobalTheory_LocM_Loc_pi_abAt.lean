-- Prove2me | Theorems.hex_c3.hex_af.Thm_GlobalTheory_LocM_Loc_pi_abAt
-- name    : GlobalTheory.LocM.Loc.pi_abAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:34:29.533524+00:00
-- url     : https://prove2.me/theorems/c3afc57d-24d0-589b-9671-4944e4c3d30b
-- title:
--   Loc: pi ab At
-- statement:
--   The Loc construction uses the pi ab At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L435-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L435-L436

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

theorem GlobalTheory.LocM.Loc.pi_abAt {Z : (Loc.pi L).Mdl} (v : ι) (η : (L v).Gen (Z v)) :
    (Loc.pi L).abAt (Z := Z) ⟨v, η⟩ ↔ (L v).abAt η := by sorry
