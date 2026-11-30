-- Prove2me | Theorems.hex_67.hex_27.Thm_Formalism_L2_SG_Saturated_sat_gen
-- name    : Formalism.L2.SG.Saturated.sat_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:59:17.716056+00:00
-- url     : https://prove2.me/theorems/6727fa4b-65a4-5f8b-b6d5-a8efb145314d
-- title:
--   Saturated: sat gen
-- statement:
--   The Saturated construction uses the sat gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L311-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L311-L313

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
variable {P : LFlag S r T' → Prop}

theorem Formalism.L2.SG.Saturated.sat_gen {g : ℕ} (hI : GenIso S r g) (hF : GenFun Λ F P g) :
    IsSat Λ F P {t | IsGen Λ F P g t} ∧ IsSat Λ F P {t | ¬ IsGen Λ F P g t} := by sorry
