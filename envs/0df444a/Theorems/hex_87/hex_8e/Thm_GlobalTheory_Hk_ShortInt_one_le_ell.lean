-- Prove2me | Theorems.hex_87.hex_8e.Thm_GlobalTheory_Hk_ShortInt_one_le_ell
-- name    : GlobalTheory.Hk.ShortInt.one_le_ell
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:01:44.177752+00:00
-- url     : https://prove2.me/theorems/878ea08f-f27d-55ce-9fb8-4abecc9d761a
-- title:
--   Short Int: one le ell
-- statement:
--   The Short Int construction uses the one le ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortInterval.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortInterval.lean#L12-L18

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionZeroFreeRegionStatement
import Definitions.hex_34.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionUniqueSimpleExceptionalZeroStatement
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZeroStatement
import Definitions.hex_b4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRayClassLFunctionRealZeroFarFromOneStatement
import Definitions.hex_ee.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrivialClassShortInterval
import Theorems.hex_58.hex_8f.Thm_GlobalTheory_Hk_LogDerivHalf_one_le_ell
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_Hk_PsiExc_one_le_ell
import Theorems.hex_f7.hex_cc.Thm_GlobalTheory_Hk_ZeroFree_one_le_ell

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

theorem GlobalTheory.Hk.ShortInt.one_le_ell (𝓕 : LFam) (t : ℝ) : 1 ≤ 𝓕.ell t := by sorry
