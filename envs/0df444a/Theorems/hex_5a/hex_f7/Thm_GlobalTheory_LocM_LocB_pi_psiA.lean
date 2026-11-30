-- Prove2me | Theorems.hex_5a.hex_f7.Thm_GlobalTheory_LocM_LocB_pi_psiA
-- name    : GlobalTheory.LocM.LocB.pi_psiA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:50.86057+00:00
-- url     : https://prove2.me/theorems/5af76ce9-58f5-5475-aa18-c3402c7f5067
-- title:
--   Loc B: pi psi A
-- statement:
--   The Loc B construction uses the pi psi A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L734-L735
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L734-L735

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

theorem GlobalTheory.LocM.LocB.pi_psiA {Z : (Loc.pi L).Mdl} (v : ι) (y : (L v).Pt (Z v)) :
    (LocB.pi B α hα).psiA (Z := Z) ⟨v, y⟩ = (B v).psiA y := by sorry

attribute [defeq] GlobalTheory.LocM.LocB.pi_psiA
