-- Prove2me | Theorems.hex_65.hex_e1.Thm_Formalism_MainNotions_ThetaNormsAndLinks_closedStatement_of_pointwise
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.closedStatement_of_pointwise
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:11:29.351033+00:00
-- url     : https://prove2.me/theorems/65e1bbcd-dfd3-5b14-870d-507d26411b99
-- title:
--   Theta Norms And Links: closed Statement of pointwise
-- statement:
--   The Theta Norms And Links construction uses the closed Statement of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L813-L817
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L813-L817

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.closedStatement_of_pointwise (𝒞 : Formalism.MainNotions.FamClass)
    (h : ∀ (H : WeightAlgebra.KHyp) (C2h A2 CR CRd : ℝ), 2 ≤ CRd → ∀ (D : D7) (L : SizeData₂ D) (nch : NChoice D) (X : LiftErrorLocal.Loc D nch)
      (Z : Loc8 X) (CT : ℝ), Stmt D L X Z H C2h A2 CR CT CRd) : ClosedAbsoluteShare 𝒞 := by sorry
