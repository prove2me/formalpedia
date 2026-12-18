-- Prove2me | Theorems.hex_68.hex_fd.Thm_UpperTheory_Gal_productCup_of_system_wdUni_of
-- name    : UpperTheory.Gal.productCup_of_system.wdUni_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:32:57.300426+00:00
-- url     : https://prove2.me/theorems/68fd9261-4001-527e-834f-236f9b8c4214
-- title:
--   product Cup of system: wd Uni of
-- statement:
--   The product Cup of system construction uses the wd Uni of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PWdUni.lean#L79-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PWdUni.lean#L79-L96

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_1e.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PWdUni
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

theorem UpperTheory.Gal.productCup_of_system.wdUni_of :
    WdUni := by sorry
