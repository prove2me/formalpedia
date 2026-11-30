-- Prove2me | Theorems.hex_be.hex_96.Thm_Formalism_L2_SG_TermDef_isRel_mk
-- name    : Formalism.L2.SG.TermDef.isRel_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:41:11.673672+00:00
-- url     : https://prove2.me/theorems/be96d773-2f4a-4b74-847a-e2cf1cde4d9d
-- title:
--   Term Def: is Rel mk
-- statement:
--   The Term Def construction uses the is Rel mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermDef.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermDef.lean#L91-L99

import Mathlib
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermDef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (P : LFlag S r T' → Prop)
variable {Λ F P}

theorem Formalism.L2.SG.TermDef.isRel_mk (K : Type) [Field K] [Algebra K E] (hR : RelFun Λ F P K) (x : Carrier P) :
    IsRel Λ F P K (mk Λ F P x) ↔ Relevant K F.fl x.1.fl := by sorry
