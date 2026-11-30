-- Prove2me | Theorems.hex_b9.hex_0d.Thm_Formalism_MainNotions_ThetaNormsAndLinks_eG_comm
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.eG_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:49:46.647253+00:00
-- url     : https://prove2.me/theorems/b90da8b3-40f8-57a0-9f80-619cbe949512
-- title:
--   Theta Norms And Links: e G comm
-- statement:
--   The Theta Norms And Links construction uses the e G comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L582-L590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L582-L590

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.eG_comm (D : D7) (i : D.ntw.Tw) (j : ℕ) (b : Bool) (g : G0g D.nd) (x : D.nexp.Fm i j b) :
    D.nexp.actG i j b g (IntegralHeckeForms.eG D.nexp i j b x) = IntegralHeckeForms.eG D.nexp i j b (D.nexp.actG i j b g x) := by sorry
