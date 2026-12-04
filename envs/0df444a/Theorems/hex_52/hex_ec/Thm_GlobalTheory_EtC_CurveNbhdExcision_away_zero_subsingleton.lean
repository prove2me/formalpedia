-- Prove2me | Theorems.hex_52.hex_ec.Thm_GlobalTheory_EtC_CurveNbhdExcision_away_zero_subsingleton
-- name    : GlobalTheory.EtC.CurveNbhdExcision.away_zero_subsingleton
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:44:13.675789+00:00
-- url     : https://prove2.me/theorems/52ecaed0-6a0e-5047-9df2-2abf24cab46c
-- title:
--   Curve Nbhd Excision: away zero subsingleton
-- statement:
--   The Curve Nbhd Excision construction uses the away zero subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleNbhdKillingCurveCohomologyClass.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleNbhdKillingCurveCohomologyClass.lean#L21-L24

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_2e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijectiveStatement
import Definitions.hex_9b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalVanishingCohomologyStatement
import Definitions.hex_e6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleNbhdKillingCurveCohomologyClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CurveNbhdExcision

theorem GlobalTheory.EtC.CurveNbhdExcision.away_zero_subsingleton (B : Type) [CommRing B] : Subsingleton (Localization.Away (0 : B)) := by sorry
