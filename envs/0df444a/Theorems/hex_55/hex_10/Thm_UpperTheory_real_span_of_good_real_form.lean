-- Prove2me | Theorems.hex_55.hex_10.Thm_UpperTheory_real_span_of_good_real_form
-- name    : UpperTheory.real_span_of_good_real_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:11:15.750457+00:00
-- url     : https://prove2.me/theorems/55106fe4-701a-538d-b658-8e4315d63c69
-- title:
--   Upper Theory: real span of good real form
-- statement:
--   The Upper Theory construction uses the real span of good real form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/RealSpanOfGoodRealForm.lean#L6-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/RealSpanOfGoodRealForm.lean#L6-L26

import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Definitions.hex_ff.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Spanpsd
import Definitions.hex_8f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_SimpSpan
import Definitions.hex_c0.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RealSpanOfGoodRealForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open UpperTheory.V UpperTheory.V.KT UpperTheory.V.Af.BA

theorem UpperTheory.real_span_of_good_real_form :
    UpperTheory.V.Af.BA.RePart → UpperTheory.V.Af.BA.ReInv → UpperTheory.V.Af.BA.GoodRe → UpperTheory.V.Af.BA.SpanRe := by sorry
