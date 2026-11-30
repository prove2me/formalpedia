-- Prove2me | Theorems.hex_50.hex_d4.Thm_Formalism_MainNotions_ThetaNormsAndLinks_link_from_inputs_holds
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.link_from_inputs_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:49:49.281271+00:00
-- url     : https://prove2.me/theorems/50d44543-9cbc-5445-aaa9-7a8009082c55
-- title:
--   Theta Norms And Links: link from inputs holds
-- statement:
--   The Theta Norms And Links construction uses the link from inputs holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L731-L755
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L731-L755

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM

theorem Formalism.MainNotions.ThetaNormsAndLinks.link_from_inputs_holds (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (Z : Loc8 X) : LinkFromInputs D X Z := by sorry
