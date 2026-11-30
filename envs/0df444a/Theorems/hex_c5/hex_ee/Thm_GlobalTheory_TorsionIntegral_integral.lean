-- Prove2me | Theorems.hex_c5.hex_ee.Thm_GlobalTheory_TorsionIntegral_integral
-- name    : GlobalTheory.TorsionIntegral.integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:36:29.291224+00:00
-- url     : https://prove2.me/theorems/c5eeb0d9-55ff-53dc-8c65-91ec0c60abb0
-- title:
--   Torsion Integral: integral
-- statement:
--   The Torsion Integral construction uses the integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPTorsionIntegralAndDistinctMod.lean#L221-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPTorsionIntegralAndDistinctMod.lean#L221-L239

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.TorsionIntegral
open IsLocalRing

theorem GlobalTheory.TorsionIntegral.integral (L : PeriodPair) (W : ValuationSubring ℂ) (m : ℕ) (h2 : (2 : ℂ)⁻¹ ∈ W)
    (hg2 : L.g₂ ∈ W) (hg3 : L.g₃ ∈ W) (hm0 : m ≠ 0) (hm : (m : ℂ)⁻¹ ∈ W) {t : ℂ}
    (hmt : (m : ℂ) * t ∈ L.lattice) (ht : t ∉ L.lattice) : L.weierstrassP t ∈ W := by sorry
