-- Prove2me | Theorems.hex_65.hex_df.Thm_GlobalTheory_TorsionIntegral_sum_prod
-- name    : GlobalTheory.TorsionIntegral.sum_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:06:33.622452+00:00
-- url     : https://prove2.me/theorems/65df5417-86e1-54e0-80fb-6c7c8f221ad4
-- title:
--   Torsion Integral: sum prod
-- statement:
--   The Torsion Integral construction uses the sum prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPTorsionIntegralAndDistinctMod.lean#L39-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPTorsionIntegralAndDistinctMod.lean#L39-L71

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

theorem GlobalTheory.TorsionIntegral.sum_prod (L : PeriodPair) {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hne : L.weierstrassP z ≠ L.weierstrassP w) :
    (L.weierstrassP (z + w) + L.weierstrassP (z - w)) * (L.weierstrassP z - L.weierstrassP w) ^ 2 =
      2 * L.weierstrassP z * L.weierstrassP w * (L.weierstrassP z + L.weierstrassP w)
        - L.g₂ / 2 * (L.weierstrassP z + L.weierstrassP w) - L.g₃ ∧
    L.weierstrassP (z + w) * L.weierstrassP (z - w) * (L.weierstrassP z - L.weierstrassP w) ^ 2 =
      (L.weierstrassP z * L.weierstrassP w + L.g₂ / 4) ^ 2
        + L.g₃ * (L.weierstrassP z + L.weierstrassP w) := by sorry
