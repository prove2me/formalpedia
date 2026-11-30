-- Prove2me | Theorems.hex_7c.hex_78.Thm_Formalism_MainNotions_ThetaNormsAndLinks_stmtLK
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.stmtLK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:02:03.432896+00:00
-- url     : https://prove2.me/theorems/7c7897d6-d211-5b15-8089-2ae796d919a8
-- title:
--   Theta Norms And Links: stmt LK
-- statement:
--   The Theta Norms And Links construction uses the stmt LK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L693-L729
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L693-L729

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.stmtLK (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) : LinkLatticesFromInputs D X := by sorry
