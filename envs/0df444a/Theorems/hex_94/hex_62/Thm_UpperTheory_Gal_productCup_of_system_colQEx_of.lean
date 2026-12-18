-- Prove2me | Theorems.hex_94.hex_62.Thm_UpperTheory_Gal_productCup_of_system_colQEx_of
-- name    : UpperTheory.Gal.productCup_of_system.colQEx_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:33:10.607581+00:00
-- url     : https://prove2.me/theorems/94626569-ad63-5846-aa85-ae8f53e5d573
-- title:
--   product Cup of system: col QEx of
-- statement:
--   The product Cup of system construction uses the col QEx of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PColQEx.lean#L22-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PColQEx.lean#L22-L165

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_67.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PColQEx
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

theorem UpperTheory.Gal.productCup_of_system.colQEx_of :
    WdUni → ColQEx := by sorry
