-- Prove2me | Theorems.hex_5d.hex_4a.Thm_Formalism_MainNotions_ThetaNormsAndLinks_span_Mj
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.span_Mj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:54:00.488065+00:00
-- url     : https://prove2.me/theorems/5d4a26ce-29d9-50e6-bffa-e4f3d89b0698
-- title:
--   Theta Norms And Links: span Mj
-- statement:
--   The Theta Norms And Links construction uses the span Mj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L599-L611
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L599-L611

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.span_Mj (D : D7) (i : D.ntw.Tw) (j : ℕ) (b : Bool)
    (hS : Submodule.span (FractionRing (D.ntw.O i)) (IntegralHeckeForms.Mall D.nexp i j b : Set (D.nexp.Fm i j b)) =
      IntegralHeckeForms.Fm0 D.nexp i j b) : LiftErrorLocal.spK (LiftErrorLocal.Mj D i j b) = IntegralHeckeForms.V0 D.nexp i j b := by sorry
