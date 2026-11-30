-- Prove2me | Theorems.hex_b4.hex_ad.Thm_Formalism_MainNotions_ThetaNormsAndLinks_twOK_one
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.twOK_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:51:34.521129+00:00
-- url     : https://prove2.me/theorems/b4ad74e6-77c1-5240-81b4-23edd8bda024
-- title:
--   Theta Norms And Links: tw OK one
-- statement:
--   The Theta Norms And Links construction uses the tw OK one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L684-L691
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L684-L691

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.twOK_one (D : D7) (i : D.ntw.Tw) (k : ℕ) :
    IntegralHeckeForms.TwOK (X := D.ntw) i k ∅ (1 : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* (D.ntw.Ok i k)ˣ) := by sorry
