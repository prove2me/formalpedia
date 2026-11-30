-- Prove2me | Theorems.hex_9c.hex_cb.Thm_Formalism_L2_SG_Saturated_sat_famOf
-- name    : Formalism.L2.SG.Saturated.sat_famOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:30:11.819859+00:00
-- url     : https://prove2.me/theorems/9ccbba51-7336-5d24-af38-6c6b9eaaba82
-- title:
--   Saturated: sat fam Of
-- statement:
--   The Saturated construction uses the sat fam Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L274-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L274-L278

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

theorem Formalism.L2.SG.Saturated.sat_famOf {Q : LFlag S r T' → Prop} (hQ : Inv Λ F Q) (hF : QFun Λ F P Q) :
    IsSat Λ F P (famOf Λ F P Q) := by sorry
