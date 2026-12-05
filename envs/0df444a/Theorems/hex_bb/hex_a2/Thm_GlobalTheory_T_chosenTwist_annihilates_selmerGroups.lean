-- Prove2me | Theorems.hex_bb.hex_a2.Thm_GlobalTheory_T_chosenTwist_annihilates_selmerGroups
-- name    : GlobalTheory.T.chosenTwist_annihilates_selmerGroups
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:30:23.646997+00:00
-- url     : https://prove2.me/theorems/bba28dcd-fd6e-5957-908b-ec795bbb9dfa
-- title:
--   T: chosen Twist annihilates selmer Groups
-- statement:
--   The T construction uses the chosen Twist annihilates selmer Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChosenTwistAnnihilatesSelmerGroupsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChosenTwistAnnihilatesSelmerGroupsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenTwistAnnihilatesSelmerGroups
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_dc.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenTwistAnnihilatesSelmerGroupsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chosenTwist_annihilates_selmerGroups : ∀ (D : D7) (C : NChoice D) (I : TwIn D) (ρ : FamilyRepresentationConstants.RhoFam D), NChTie D C → TwGoodAt D C I → KillingConditions.SignatureChoiceCondition ρ C → KillingConditions.KillAt ρ := by sorry
