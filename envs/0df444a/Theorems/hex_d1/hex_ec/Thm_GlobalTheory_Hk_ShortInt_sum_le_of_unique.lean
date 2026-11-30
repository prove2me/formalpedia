-- Prove2me | Theorems.hex_d1.hex_ec.Thm_GlobalTheory_Hk_ShortInt_sum_le_of_unique
-- name    : GlobalTheory.Hk.ShortInt.sum_le_of_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:01:20.708141+00:00
-- url     : https://prove2.me/theorems/d1ec867c-27f2-5eeb-b047-d8ef06484243
-- title:
--   Short Int: sum le of unique
-- statement:
--   The Short Int construction uses the sum le of unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortInterval.lean#L166-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortInterval.lean#L166-L179

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionZeroFreeRegionStatement
import Definitions.hex_34.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionUniqueSimpleExceptionalZeroStatement
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZeroStatement
import Definitions.hex_b4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRayClassLFunctionRealZeroFarFromOneStatement
import Definitions.hex_ee.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrivialClassShortInterval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.ShortInt

theorem GlobalTheory.Hk.ShortInt.sum_le_of_unique {ι : Type} [Fintype ι] (Z : ι → Finset ℝ) (f : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ i j β β', β ∈ Z i → β' ∈ Z j → i = j ∧ β = β') (hf : ∀ i, ∀ β ∈ Z i, f β ≤ M) :
    ∑ i, ∑ β ∈ Z i, f β ≤ M := by sorry
