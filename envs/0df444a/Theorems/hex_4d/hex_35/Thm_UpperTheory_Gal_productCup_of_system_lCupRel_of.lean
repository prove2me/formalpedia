-- Prove2me | Theorems.hex_4d.hex_35.Thm_UpperTheory_Gal_productCup_of_system_lCupRel_of
-- name    : UpperTheory.Gal.productCup_of_system.lCupRel_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:36:41.017515+00:00
-- url     : https://prove2.me/theorems/4d35a498-6cea-5d2d-8159-f813872ddd4f
-- title:
--   product Cup of system: l Cup Rel of
-- statement:
--   The product Cup of system construction uses the l Cup Rel of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLCupRel.lean#L281-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLCupRel.lean#L281-L410

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_f0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeltaCupProduct
import Definitions.hex_ca.hex_05.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLCupRel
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

theorem UpperTheory.Gal.productCup_of_system.lCupRel_of :
    WdUni → LCupRel := by sorry
