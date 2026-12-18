-- Prove2me | Theorems.hex_d3.hex_84.Thm_UpperTheory_Gal_productCup_of_system_dtBasic_of
-- name    : UpperTheory.Gal.productCup_of_system.dtBasic_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:59:32.819432+00:00
-- url     : https://prove2.me/theorems/d3848b9e-91bf-5564-b42d-23105bbc286c
-- title:
--   product Cup of system: dt Basic of
-- statement:
--   The product Cup of system construction uses the dt Basic of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PDtBasic.lean#L35-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PDtBasic.lean#L35-L88

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_33.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PDtBasic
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

theorem UpperTheory.Gal.productCup_of_system.dtBasic_of :
    DtBasic := by sorry
