-- Prove2me | Theorems.hex_a1.hex_b6.Thm_UpperTheory_TNZ_step_scalarInertia
-- name    : UpperTheory.TNZ.step_scalarInertia
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:38:17.00469+00:00
-- url     : https://prove2.me/theorems/a1b6c81e-eeec-51d5-b2c5-48076ac7042f
-- title:
--   TNZ: step scalar Inertia
-- statement:
--   The TNZ construction uses the step scalar Inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ScalarInertia.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ScalarInertia.lean#L63-L70

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_6e.hex_b0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne
open UpperTheory UpperTheory.TNZ
open ScalarInertia

theorem UpperTheory.TNZ.step_scalarInertia : ScalarOnInertiaProp := by sorry
