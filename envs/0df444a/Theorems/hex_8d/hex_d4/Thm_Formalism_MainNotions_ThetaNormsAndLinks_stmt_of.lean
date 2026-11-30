-- Prove2me | Theorems.hex_8d.hex_d4.Thm_Formalism_MainNotions_ThetaNormsAndLinks_stmt_of
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.stmt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:09:33.032863+00:00
-- url     : https://prove2.me/theorems/8dd47aa7-7208-5fb3-9184-46df1a946c24
-- title:
--   Theta Norms And Links: stmt of
-- statement:
--   The Theta Norms And Links construction uses the stmt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L757-L767
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L757-L767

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.stmt_of (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (Z : Loc8 X) (H : WeightAlgebra.KHyp)
    (C2 A2 CR CT CRd : ℝ) (h3 : CoveringRadiusFromTransference D X CRd) (h5 : GGFromIrreducibility D nch) : Stmt D L X Z H C2 A2 CR CT CRd := by sorry
