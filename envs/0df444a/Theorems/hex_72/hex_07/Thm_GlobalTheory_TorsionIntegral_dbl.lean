-- Prove2me | Theorems.hex_72.hex_07.Thm_GlobalTheory_TorsionIntegral_dbl
-- name    : GlobalTheory.TorsionIntegral.dbl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:36:26.181167+00:00
-- url     : https://prove2.me/theorems/72075a8d-c295-502e-ad17-457ae5f2a681
-- title:
--   Torsion Integral: dbl
-- statement:
--   The Torsion Integral construction uses the dbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPTorsionIntegralAndDistinctMod.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPTorsionIntegralAndDistinctMod.lean#L10-L29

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

theorem GlobalTheory.TorsionIntegral.dbl (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) (h2 : w + w ∉ L.lattice) :
    L.weierstrassP (w + w) * (4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃) =
      (L.weierstrassP w ^ 2 + L.g₂ / 4) ^ 2 + 2 * L.g₃ * L.weierstrassP w := by sorry
