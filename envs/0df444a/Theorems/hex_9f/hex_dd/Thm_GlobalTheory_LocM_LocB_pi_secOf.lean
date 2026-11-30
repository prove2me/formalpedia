-- Prove2me | Theorems.hex_9f.hex_dd.Thm_GlobalTheory_LocM_LocB_pi_secOf
-- name    : GlobalTheory.LocM.LocB.pi_secOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:50.711006+00:00
-- url     : https://prove2.me/theorems/9fddc4e2-553c-50d7-85f2-abd630bdc0be
-- title:
--   Loc B: pi sec Of
-- statement:
--   The Loc B construction uses the pi sec Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L740-L742
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L740-L742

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
variable [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (B : ∀ v, BoundaryLocalData.LocB D (L v)) (α : ℕ → 𝓞 D.host.E)
  (hα : ∀ v, (B v).alp = α)

theorem GlobalTheory.LocM.LocB.pi_secOf {F : (Loc.pi L).Sh (Loc.pi L).Xm} (φ : (Loc.pi L).GIso (LocB.pi B α hα).oX F)
    (v : ι) :
    (LocB.pi B α hα).secOf φ v = (B v).secOf (φ v) := by sorry

attribute [defeq] GlobalTheory.LocM.LocB.pi_secOf
