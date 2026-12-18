-- Prove2me | Theorems.hex_5a.hex_4e.Thm_UpperTheory_Gal_productCup_of_system_deRham_restriction_trace_degree_one
-- name    : UpperTheory.Gal.productCup_of_system.deRham_restriction_trace_degree_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:11:00.351621+00:00
-- url     : https://prove2.me/theorems/5a4e9752-975b-5905-bd28-fa69ebf2b225
-- title:
--   product Cup of system: de Rham restriction trace degree one
-- statement:
--   The product Cup of system construction uses the de Rham restriction trace degree one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/DeRhamRestrictionTraceDegreeOne.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/DeRhamRestrictionTraceDegreeOne.lean#L8-L16

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_52.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceCechCochainFractionEqSumFibreStatement
import Definitions.hex_9d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTopDegreeCoefficientFormAndEqOnTopFormsStatement
import Definitions.hex_27.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeRhamRestrictionTraceDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.deRham_restriction_trace_degree_one :
    ResidueOfTraceIsFiberSum := by sorry
