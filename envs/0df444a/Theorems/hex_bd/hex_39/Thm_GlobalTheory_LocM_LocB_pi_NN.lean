-- Prove2me | Theorems.hex_bd.hex_39.Thm_GlobalTheory_LocM_LocB_pi_NN
-- name    : GlobalTheory.LocM.LocB.pi_NN
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:47:02.100162+00:00
-- url     : https://prove2.me/theorems/bd39904c-73bb-55f3-afb7-ebb51a3148f2
-- title:
--   Loc B: pi NN
-- statement:
--   The Loc B construction uses the pi NN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L750-L751
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L750-L751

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

theorem GlobalTheory.LocM.LocB.pi_NN (v : ι) (y : (L v).Pt (L v).Xm) (nW n : ℕ) :
    (LocB.pi B α hα).NN ⟨v, y⟩ nW n = (B v).NN y nW n := by sorry

attribute [defeq] GlobalTheory.LocM.LocB.pi_NN
