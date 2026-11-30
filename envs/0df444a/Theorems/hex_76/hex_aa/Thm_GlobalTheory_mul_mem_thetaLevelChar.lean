-- Prove2me | Theorems.hex_76.hex_aa.Thm_GlobalTheory_mul_mem_thetaLevelChar
-- name    : GlobalTheory.mul_mem_thetaLevelChar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T16:37:20.558257+00:00
-- url     : https://prove2.me/theorems/76aa747d-6070-4f1f-bfcc-14def0f9e508
-- title:
--   Global Theory: mul mem theta Level Char
-- statement:
--   The Global Theory construction uses the mul mem theta Level Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/EqZeroOfSemicharacterMultiplier.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/EqZeroOfSemicharacterMultiplier.lean#L77-L80

import Mathlib
import Definitions.hex_a0.hex_03.Def_ReciprocityTheory_ThetaQuasiPeriods_Change
import Definitions.hex_9f.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousRl
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex Matrix ReciprocityTheory.PTheta
open GlobalTheory
variable {ι : Type} [Fintype ι]
variable {N M : ℕ} {τ : Matrix ι ι ℂ} {a b : ι → ℝ} {f g : (ι → ℂ) → ℂ}

theorem GlobalTheory.mul_mem_thetaLevelChar (hf : f ∈ thetaLevelChar a b N τ)
    (hg : g ∈ thetaLevelChar a b M τ) : f * g ∈ thetaLevelChar a b (N + M) τ := by sorry
