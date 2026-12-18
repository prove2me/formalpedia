-- Prove2me | Theorems.hex_5d.hex_5e.Thm_UpperTheory_Gal_productCup_of_system_resVal_of
-- name    : UpperTheory.Gal.productCup_of_system.resVal_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:07:09.516526+00:00
-- url     : https://prove2.me/theorems/5d5e8ba2-381b-5c41-a7cf-d9f4f4fe3c45
-- title:
--   product Cup of system: res Val of
-- statement:
--   The product Cup of system construction uses the res Val of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PResVal.lean#L64-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PResVal.lean#L64-L126

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_0a.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PResVal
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

theorem UpperTheory.Gal.productCup_of_system.resVal_of :
    ValBasic → ResVal := by sorry
