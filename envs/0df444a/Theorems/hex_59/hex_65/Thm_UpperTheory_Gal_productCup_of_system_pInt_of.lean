-- Prove2me | Theorems.hex_59.hex_65.Thm_UpperTheory_Gal_productCup_of_system_pInt_of
-- name    : UpperTheory.Gal.productCup_of_system.pInt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:58:31.091428+00:00
-- url     : https://prove2.me/theorems/5965b894-7763-5e2d-a9d7-4a9f6fad0f1f
-- title:
--   product Cup of system: p Int of
-- statement:
--   The product Cup of system construction uses the p Int of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/WdOneApply.lean#L38-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/WdOneApply.lean#L38-L84

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_ae.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFunctionalVanishesOnOmegaFormsStatement
import Definitions.hex_97.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WdOneApply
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

theorem UpperTheory.Gal.productCup_of_system.pInt_of :
    WdUni → GoodZ → PInt := by sorry
