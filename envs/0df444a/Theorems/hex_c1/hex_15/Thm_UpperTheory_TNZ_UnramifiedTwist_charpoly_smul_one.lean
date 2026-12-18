-- Prove2me | Theorems.hex_c1.hex_15.Thm_UpperTheory_TNZ_UnramifiedTwist_charpoly_smul_one
-- name    : UpperTheory.TNZ.UnramifiedTwist.charpoly_smul_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:03:15.707143+00:00
-- url     : https://prove2.me/theorems/c11557ae-b192-5488-9e3c-e51a4da0c898
-- title:
--   Unramified Twist: charpoly smul one
-- statement:
--   The Unramified Twist construction uses the charpoly smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/UnramifiedTwist.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/UnramifiedTwist.lean#L14-L21

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_3e.hex_ac.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_UnramifiedTwist
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.UnramifiedTwist

theorem UpperTheory.TNZ.UnramifiedTwist.charpoly_smul_one {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (c : ℂ) :
    (c • (1 : Module.End ℂ V)).charpoly = (X - C c) ^ Module.finrank ℂ V := by sorry
