-- Prove2me | Theorems.hex_b6.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_vectorL2Norm_le_sqrt_card_mul_c692fd4fbda7
-- name    : P2M_GroundTheory_Heights__Heights_vectorL2Norm_le_sqrt_card_mul_c692fd4fbda7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:36:46.091867+00:00
-- url     : https://prove2.me/theorems/b68c1a66-7d38-5aca-9a44-d28dabd5d350
-- title:
--   P2 M Ground Theory Heights  Heights vector L2 Norm le sqrt card mul c692fd4fbda7: P2 M Ground Theory Heights  Heights vector L2 Norm le sqrt card mul c692fd4fbda7
-- statement:
--   The P2 M Ground Theory Heights  Heights vector L2 Norm le sqrt card mul c692fd4fbda7 construction uses the P2 M Ground Theory Heights  Heights vector L2 Norm le sqrt card mul c692fd4fbda7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseHeight.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseHeight.lean#L40-L46

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_23.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_vectorL2Norm_le_sqrt_card_mul_c692fd4fbda7 {m : ℕ} (w : Fin m → ℂ) {R : ℝ} (hR : 0 ≤ R) (hw : ∀ i, ‖w i‖ ≤ R) :
    l2Norm w ≤ Real.sqrt m * R := by sorry

alias «GroundTheory».«Heights₂».«Heights».«vectorL2Norm_le_sqrt_card_mul» := P2M_GroundTheory_Heights__Heights_vectorL2Norm_le_sqrt_card_mul_c692fd4fbda7
