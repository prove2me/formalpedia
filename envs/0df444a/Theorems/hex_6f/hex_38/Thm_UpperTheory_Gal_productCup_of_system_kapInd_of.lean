-- Prove2me | Theorems.hex_6f.hex_38.Thm_UpperTheory_Gal_productCup_of_system_kapInd_of
-- name    : UpperTheory.Gal.productCup_of_system.kapInd_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:51:35.023513+00:00
-- url     : https://prove2.me/theorems/6f386bb3-4f95-5696-8b73-049a4baca013
-- title:
--   product Cup of system: kap Ind of
-- statement:
--   The product Cup of system construction uses the kap Ind of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PKapInd.lean#L102-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PKapInd.lean#L102-L111

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_d8.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PKapInd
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
set_option autoImplicit false

theorem UpperTheory.Gal.productCup_of_system.kapInd_of :
    ThMu → WdUni → KapInd := by sorry
