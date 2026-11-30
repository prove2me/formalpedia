-- Prove2me | Theorems.hex_ce.hex_a1.Thm_Formalism_MainNotions_ThetaNormsAndLinks_supGroupStable_of
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.supGroupStable_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:09:37.567431+00:00
-- url     : https://prove2.me/theorems/cea1d442-5f37-55c2-8618-317c2a55b4e9
-- title:
--   Theta Norms And Links: sup Group Stable of
-- statement:
--   The Theta Norms And Links construction uses the sup Group Stable of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L314-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L314-L317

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
variable (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)

theorem Formalism.MainNotions.ThetaNormsAndLinks.supGroupStable_of (E : IntegralHeckeForms.XD D) (h : IntegralHeckeForms.adm3 D E) (hO : SupStableOffPairs D) : SupLatticeGroupStable D := by sorry
