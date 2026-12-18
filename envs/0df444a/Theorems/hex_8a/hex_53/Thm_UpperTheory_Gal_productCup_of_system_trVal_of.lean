-- Prove2me | Theorems.hex_8a.hex_53.Thm_UpperTheory_Gal_productCup_of_system_trVal_of
-- name    : UpperTheory.Gal.productCup_of_system.trVal_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:07:39.649808+00:00
-- url     : https://prove2.me/theorems/8a534000-319d-5575-90f0-cd4963a01ae7
-- title:
--   product Cup of system: tr Val of
-- statement:
--   The product Cup of system construction uses the tr Val of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PTrVal.lean#L191-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PTrVal.lean#L191-L195

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_23.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibFiniteAndSep
import Definitions.hex_19.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PTrVal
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

theorem UpperTheory.Gal.productCup_of_system.trVal_of :
    ResidueOfTraceIsFiberSum → ResVal → CRT → ValBasic → TrVal := by sorry
