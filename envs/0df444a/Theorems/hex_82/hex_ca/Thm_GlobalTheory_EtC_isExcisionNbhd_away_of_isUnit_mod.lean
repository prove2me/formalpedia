-- Prove2me | Theorems.hex_82.hex_ca.Thm_GlobalTheory_EtC_isExcisionNbhd_away_of_isUnit_mod
-- name    : GlobalTheory.EtC.isExcisionNbhd_away_of_isUnit_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:16:49.236692+00:00
-- url     : https://prove2.me/theorems/82ca9047-d310-5bd0-8900-4cf732bd8c06
-- title:
--   Et C: is Excision Nbhd away of is Unit mod
-- statement:
--   The Et C construction uses the is Excision Nbhd away of is Unit mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdAwayOfIsUnitMod.lean#L8-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdAwayOfIsUnitMod.lean#L8-L69

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_ce.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdAwayOfIsUnitMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.isExcisionNbhd_away_of_isUnit_mod : ∀ (B A' : Type) [CommRing B] [CommRing A'] [Algebra B A'] (f s : B),
    IsExcisionNbhd B A' f → IsUnit (Ideal.Quotient.mk (Ideal.span {f}) s) →
    IsExcisionNbhd B (Localization.Away (algebraMap B A' s)) f := by sorry
