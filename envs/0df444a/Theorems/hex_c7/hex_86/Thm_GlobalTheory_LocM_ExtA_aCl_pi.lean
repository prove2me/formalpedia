-- Prove2me | Theorems.hex_c7.hex_86.Thm_GlobalTheory_LocM_ExtA_aCl_pi
-- name    : GlobalTheory.LocM.ExtA.aCl_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:44:49.257011+00:00
-- url     : https://prove2.me/theorems/c78695ab-13ad-565a-89c5-4410fdefe51e
-- title:
--   Ext A: a Cl pi
-- statement:
--   The Ext A construction uses the a Cl pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L630-L636
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L630-L636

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

theorem GlobalTheory.LocM.ExtA.aCl_pi (H : ∀ v, (G v).aCl) : (ExtA.pi G).aCl := by sorry
