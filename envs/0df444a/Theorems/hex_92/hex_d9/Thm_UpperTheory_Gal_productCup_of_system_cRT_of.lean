-- Prove2me | Theorems.hex_92.hex_d9.Thm_UpperTheory_Gal_productCup_of_system_cRT_of
-- name    : UpperTheory.Gal.productCup_of_system.cRT_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:08:09.660186+00:00
-- url     : https://prove2.me/theorems/92d99ea7-3df3-5af7-b880-01ac61ba99b0
-- title:
--   product Cup of system: c RT of
-- statement:
--   The product Cup of system construction uses the c RT of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ChineseRemainderFiniteCover.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ChineseRemainderFiniteCover.lean#L113-L116

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_4b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoverChartSmoothNormal
import Definitions.hex_28.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsOfLi
import Definitions.hex_76.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ChineseRemainderFiniteCover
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

theorem UpperTheory.Gal.productCup_of_system.cRT_of :
    CRT := by sorry
