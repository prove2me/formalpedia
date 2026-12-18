-- Prove2me | Theorems.hex_a1.hex_ff.Thm_UpperTheory_Gal_productCup_of_system_rCupTop_of
-- name    : UpperTheory.Gal.productCup_of_system.rCupTop_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:04:22.572932+00:00
-- url     : https://prove2.me/theorems/a1ff5a91-1a23-5c79-9a86-852a1d00f60e
-- title:
--   product Cup of system: r Cup Top of
-- statement:
--   The product Cup of system construction uses the r Cup Top of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PRCupTop.lean#L110-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PRCupTop.lean#L110-L213

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_01.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDifferentialAdjointCupProductPairingStatement
import Definitions.hex_ae.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFunctionalVanishesOnOmegaFormsStatement
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosurePropertiesStatement
import Definitions.hex_88.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedDualRegularFormsFiniteCoverStatement
import Definitions.hex_39.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PRCupTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open GlobalTheory.W1.Lef
open scoped TensorProduct
set_option autoImplicit false
open UpperTheory.Gal.productCup_of_system.RCT

theorem UpperTheory.Gal.productCup_of_system.rCupTop_of :
    WdUni → GoodZ → RCupTop := by sorry
