-- Prove2me | Theorems.hex_95.hex_e2.Thm_UpperTheory_Gal_productCup_of_system_goodZ_of
-- name    : UpperTheory.Gal.productCup_of_system.goodZ_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:50:12.645652+00:00
-- url     : https://prove2.me/theorems/95e25554-1f97-5b7a-9f8d-aebfbf2b61f1
-- title:
--   product Cup of system: good Z of
-- statement:
--   The product Cup of system construction uses the good Z of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PGoodZ.lean#L115-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PGoodZ.lean#L115-L153

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_06.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoverRingLocalizationChart
import Definitions.hex_45.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemOmAOfMemRA
import Definitions.hex_84.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PGoodZ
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

theorem UpperTheory.Gal.productCup_of_system.goodZ_of :
    GoodZ := by sorry
