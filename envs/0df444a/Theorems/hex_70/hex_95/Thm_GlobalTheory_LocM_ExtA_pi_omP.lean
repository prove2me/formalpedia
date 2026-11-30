-- Prove2me | Theorems.hex_70.hex_95.Thm_GlobalTheory_LocM_ExtA_pi_omP
-- name    : GlobalTheory.LocM.ExtA.pi_omP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:34:07.975141+00:00
-- url     : https://prove2.me/theorems/7095b4fb-7f07-5bb9-8d58-957ae4e4e698
-- title:
--   Ext A: pi om P
-- statement:
--   The Ext A construction uses the pi om P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L554-L555
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L554-L555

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

theorem GlobalTheory.LocM.ExtA.pi_omP {n : ℕ} (h : (ExtA.pi G).HTn n) (v : ι) (y : (L v).Pt ((L v).Xn n)) :
    (ExtA.pi G).omP h ⟨v, y⟩ = (G v).omP (h v) y := by sorry

attribute [defeq] GlobalTheory.LocM.ExtA.pi_omP
