-- Prove2me | Theorems.hex_85.hex_52.Thm_GlobalTheory_LocM_ExtA_pi_blowUp_jIdl
-- name    : GlobalTheory.LocM.ExtA.pi_blowUp_jIdl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:32:19.686131+00:00
-- url     : https://prove2.me/theorems/8552f2a0-222a-579d-ae6c-4356ef833f8a
-- title:
--   Ext A: pi blow Up j Idl
-- statement:
--   The Ext A construction uses the pi blow Up j Idl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L563-L566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L563-L566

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

theorem GlobalTheory.LocM.ExtA.pi_blowUp_jIdl (b : Option ℕ) (d : (ExtA.pi G).IvD b) (v : ι) :
    (ExtA.pi G).blowUp (ModuliIntegralCharts.bs (Loc.pi L) b) ((ExtA.pi G).jIdl b d) v =
      (G v).blowUp (ModuliIntegralCharts.bs (L v) b) ((G v).jIdl b (d v)) := by sorry
