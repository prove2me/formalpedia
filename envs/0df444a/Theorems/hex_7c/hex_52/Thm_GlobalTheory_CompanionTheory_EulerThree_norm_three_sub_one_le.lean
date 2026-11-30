-- Prove2me | Theorems.hex_7c.hex_52.Thm_GlobalTheory_CompanionTheory_EulerThree_norm_three_sub_one_le
-- name    : GlobalTheory.CompanionTheory.EulerThree.norm_three_sub_one_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:30.186211+00:00
-- url     : https://prove2.me/theorems/7c52a327-c4b3-4995-895a-8c0ec908a2be
-- title:
--   Euler Three: norm three sub one le
-- statement:
--   The Euler Three construction uses the norm three sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L45-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L45-L72

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree

theorem GlobalTheory.CompanionTheory.EulerThree.norm_three_sub_one_le {y₁ y₂ y₃ : ℂ} {t : ℝ} (ht : t ≤ 1 / 2)
    (h₁ : ‖y₁‖ ≤ 2 * t) (h₂ : ‖y₂‖ ≤ 2 * t) (h₃ : ‖y₃‖ ≤ 2 * t) :
    ‖(1 + y₁) * (1 + y₂) * (1 + y₃) - 1‖ ≤ 14 * t := by sorry
