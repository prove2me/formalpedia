-- Prove2me | Theorems.hex_b9.hex_68.Thm_GlobalTheory_Hk_ShortInt_sum_psi
-- name    : GlobalTheory.Hk.ShortInt.sum_psi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:01:00.390596+00:00
-- url     : https://prove2.me/theorems/b968e025-ee12-50a0-990d-0202066ec634
-- title:
--   Short Int: sum psi
-- statement:
--   The Short Int construction uses the sum psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortInterval.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortInterval.lean#L103-L113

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

theorem GlobalTheory.Hk.ShortInt.sum_psi (𝓕 : LFam) (u : ℝ) :
    ∑ χ : AddChar 𝓕.G ℂ, 𝓕.psi χ u =
      (((Fintype.card 𝓕.G : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, 𝓕.lam 0 n : ℝ) : ℂ) := by sorry
