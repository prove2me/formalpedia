-- Prove2me | Theorems.hex_58.hex_c9.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_eqv_spInc
-- name    : GlobalTheory.GenusTwoPureComparison.Cmp.eqv_spInc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:17:40.299336+00:00
-- url     : https://prove2.me/theorems/58c9f0d5-791f-53a8-8085-c68db97da1c8
-- title:
--   Cmp: eqv sp Inc
-- statement:
--   The Cmp construction uses the eqv sp Inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueFieldOfAic.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueFieldOfAic.lean#L101-L103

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

theorem GlobalTheory.GenusTwoPureComparison.Cmp.eqv_spInc (hE2 : E2) (hT : AIC T) (q : ℕ) (hq : IsUnit (q : T)) {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of T)) [IsProper p] (i : ℤ) : Eqv (ZMod q) (sch.map (spInc p)) (tw q i) := by sorry
