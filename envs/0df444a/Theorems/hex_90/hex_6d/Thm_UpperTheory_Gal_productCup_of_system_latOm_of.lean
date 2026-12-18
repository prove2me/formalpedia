-- Prove2me | Theorems.hex_90.hex_6d.Thm_UpperTheory_Gal_productCup_of_system_latOm_of
-- name    : UpperTheory.Gal.productCup_of_system.latOm_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:59:33.076992+00:00
-- url     : https://prove2.me/theorems/906df76e-5343-5040-a4d2-784f1df6d074
-- title:
--   product Cup of system: lat Om of
-- statement:
--   The product Cup of system construction uses the lat Om of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLatOm.lean#L155-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLatOm.lean#L155-L169

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFormsIsBundleProjectiveCoverStatement
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoetheStatement
import Definitions.hex_34.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLatOm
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

theorem UpperTheory.Gal.productCup_of_system.latOm_of :
    LatOm := by sorry
