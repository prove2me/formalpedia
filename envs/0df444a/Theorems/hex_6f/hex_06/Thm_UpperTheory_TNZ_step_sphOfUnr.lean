-- Prove2me | Theorems.hex_6f.hex_06.Thm_UpperTheory_TNZ_step_sphOfUnr
-- name    : UpperTheory.TNZ.step_sphOfUnr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T10:48:35.023476+00:00
-- url     : https://prove2.me/theorems/6f06e4ac-65d6-5741-828a-a4e9eee9785a
-- title:
--   TNZ: step sph Of Unr
-- statement:
--   The TNZ construction uses the step sph Of Unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SphericalOfUnramified.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SphericalOfUnramified.lean#L14-L20

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_d8.hex_5d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SphericalOfUnramified
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.TNZ

theorem UpperTheory.TNZ.step_sphOfUnr : SphericalOfUnramifiedProp := by sorry
