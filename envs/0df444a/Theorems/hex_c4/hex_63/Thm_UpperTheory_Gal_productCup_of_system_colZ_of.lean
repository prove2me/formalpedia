-- Prove2me | Theorems.hex_c4.hex_63.Thm_UpperTheory_Gal_productCup_of_system_colZ_of
-- name    : UpperTheory.Gal.productCup_of_system.colZ_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:55:41.291421+00:00
-- url     : https://prove2.me/theorems/c4630519-39ac-5638-b48b-b4a1c50b82e3
-- title:
--   product Cup of system: col Z of
-- statement:
--   The product Cup of system construction uses the col Z of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/SmRangeCongr.lean#L204-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/SmRangeCongr.lean#L204-L235

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_06.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraStandardOpenIffPowSmulStatement
import Definitions.hex_ba.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_SmRangeCongr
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

theorem UpperTheory.Gal.productCup_of_system.colZ_of :
    RegLat → LatOm → DualForm → K1 → LocD → GoodZ → ColZ := by sorry
