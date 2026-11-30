-- Prove2me | Theorems.hex_b4.hex_5a.Thm_GlobalTheory_LocM_ExtA_pi_spz
-- name    : GlobalTheory.LocM.ExtA.pi_spz
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:53:37.159271+00:00
-- url     : https://prove2.me/theorems/b45a6f28-e4ca-53a7-8131-99125e17a39f
-- title:
--   Ext A: pi spz
-- statement:
--   The Ext A construction uses the pi spz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L557-L558
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L557-L558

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
variable [Finite ι] [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (G : ∀ v, ModuliIntegralCharts.ExtA D (L v))

theorem GlobalTheory.LocM.ExtA.pi_spz {Z : (Loc.pi L).Mdl} (v : ι) (x x' : (G v).ZP (Z v)) :
    (ExtA.pi G).spz (Z := Z) ⟨v, x⟩ ⟨v, x'⟩ ↔ (G v).spz x x' := by sorry
