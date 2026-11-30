-- Prove2me | Theorems.hex_8b.hex_26.Thm_Formalism_L2_SG_Saturated_generic_of_not_BBneP
-- name    : Formalism.L2.SG.Saturated.generic_of_not_BBneP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:35:53.156058+00:00
-- url     : https://prove2.me/theorems/8b26e23a-21a4-5210-837f-cd7ca4e001c7
-- title:
--   Saturated: generic of not BBne P
-- statement:
--   The Saturated construction uses the generic of not BBne P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L197-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L197-L205

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}

theorem Formalism.L2.SG.Saturated.generic_of_not_BBneP {g : ℕ} {F' : LFlag S r T'} (hI : MplusIndep Λ F g F') (hL : IsLift Λ F)
    (hF : IsFixedConv Λ g F)
    (hadm : IsAdmissible Λ g F F') (h : ∀ P, ¬ BBneP Λ g F F' P) : IsGeneric Λ g F F' := by sorry
