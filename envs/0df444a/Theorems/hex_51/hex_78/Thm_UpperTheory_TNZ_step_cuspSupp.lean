-- Prove2me | Theorems.hex_51.hex_78.Thm_UpperTheory_TNZ_step_cuspSupp
-- name    : UpperTheory.TNZ.step_cuspSupp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:48:35.701517+00:00
-- url     : https://prove2.me/theorems/517814a0-5f9a-5051-8fab-4bfe4bdd1e57
-- title:
--   TNZ: step cusp Supp
-- statement:
--   The TNZ construction uses the step cusp Supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/CuspidalSupport2.lean#L39-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/CuspidalSupport2.lean#L39-L68

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalRepGLExistsSatakeParameters
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalSeriesSubquotientOfCharacters
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_f8.hex_9b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CuspidalSupport2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open CuspidalSupport₂

theorem UpperTheory.TNZ.step_cuspSupp : CuspidalSupportProp := by sorry
