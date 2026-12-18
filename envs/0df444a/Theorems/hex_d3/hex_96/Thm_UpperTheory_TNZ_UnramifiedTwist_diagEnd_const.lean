-- Prove2me | Theorems.hex_d3.hex_96.Thm_UpperTheory_TNZ_UnramifiedTwist_diagEnd_const
-- name    : UpperTheory.TNZ.UnramifiedTwist.diagEnd_const
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T09:58:27.871425+00:00
-- url     : https://prove2.me/theorems/d396f3a2-af53-5965-abd1-f0bdbab5d1e1
-- title:
--   Unramified Twist: diag End const
-- statement:
--   The Unramified Twist construction uses the diag End const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/UnramifiedTwist.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/UnramifiedTwist.lean#L23-L25

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_3e.hex_ac.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_UnramifiedTwist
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

theorem UpperTheory.TNZ.UnramifiedTwist.diagEnd_const (c : ℂ) :
    diagEnd (fun _ : Fin 1 => c) = c • (1 : Module.End ℂ (Fin 1 → ℂ)) := by sorry
