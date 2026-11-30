-- Prove2me | Theorems.hex_a0.hex_ce.Thm_Formalism_MainNotions_ThetaNormsAndLinks_run_conditions_holds
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.run_conditions_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:49:46.348864+00:00
-- url     : https://prove2.me/theorems/a0ce5bb2-5b16-51b2-b8d7-64bdcb07c1db
-- title:
--   Theta Norms And Links: run conditions holds
-- statement:
--   The Theta Norms And Links construction uses the run conditions holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L495-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L495-L505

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.run_conditions_holds (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (H : WeightAlgebra.KHyp)
    (C2 A2 CR CT CRd : ℝ) : RunFromInputs D L X H C2 A2 CR CT CRd := by sorry
