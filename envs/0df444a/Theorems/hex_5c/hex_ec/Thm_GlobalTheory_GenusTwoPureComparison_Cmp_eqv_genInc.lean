-- Prove2me | Theorems.hex_5c.hex_ec.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_eqv_genInc
-- name    : GlobalTheory.GenusTwoPureComparison.Cmp.eqv_genInc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:17:40.773133+00:00
-- url     : https://prove2.me/theorems/5cecd09a-853b-5195-b19f-7beb0b2d864c
-- title:
--   Cmp: eqv gen Inc
-- statement:
--   The Cmp construction uses the eqv gen Inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueFieldOfAic.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueFieldOfAic.lean#L105-L107

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueFieldOfAic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusTwoPureComparison GlobalTheory.GenusTwoPureComparison.Cmp
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
variable {T : Type} [CommRing T] [IsDomain T] [IsLocalRing T]

theorem GlobalTheory.GenusTwoPureComparison.Cmp.eqv_genInc (hE3 : E3) (hT : AIC T) (q : ℕ) [NeZero q] (hq : IsUnit (q : T)) {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of T)) [Smooth p] (i : ℤ) : Eqv (ZMod q) (sch.map (genInc p)) (tw q i) := by sorry
