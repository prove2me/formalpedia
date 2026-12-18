-- Prove2me | Theorems.hex_c1.hex_63.Thm_UpperTheory_Gal_productCup_of_system_kunDec_of
-- name    : UpperTheory.Gal.productCup_of_system.kunDec_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:48:18.530613+00:00
-- url     : https://prove2.me/theorems/c1639664-4443-5b7a-8777-3cc3c499fd17
-- title:
--   product Cup of system: kun Dec of
-- statement:
--   The product Cup of system construction uses the kun Dec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PKunDec.lean#L216-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PKunDec.lean#L216-L233

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
import Definitions.hex_93.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PKunDec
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

theorem UpperTheory.Gal.productCup_of_system.kunDec_of :
    WdUni → KunDec := by sorry
