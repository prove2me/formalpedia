-- Prove2me | Theorems.hex_8a.hex_39.Thm_Formalism_MainNotions_ThetaNormsAndLinks_zO_mem
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.zO_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:00:15.395325+00:00
-- url     : https://prove2.me/theorems/8a39693f-5c72-5798-bbab-ae0aa36635ab
-- title:
--   Theta Norms And Links: z O mem
-- statement:
--   The Theta Norms And Links construction uses the z O mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L519-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L519-L533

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.zO_mem (D : D7) (i : D.ntw.Tw) (j : ℕ) (b : Bool)
    (hS : ∀ g : G0g D.nd, (D.nexp.Bsup i j b).map
      ((D.nexp.actG i j b g).toLinearMap.restrictScalars (D.ntw.O i)) ≤ D.nexp.Bsup i j b)
    (z : MonoidAlgebra (D.ntw.O i) (G0g D.nd)) (x : D.nexp.Fm i j b) (hx : x ∈ D.nexp.Bsup i j b) :
    IntegralHeckeForms.zO D.nexp i j b z x ∈ D.nexp.Bsup i j b := by sorry
