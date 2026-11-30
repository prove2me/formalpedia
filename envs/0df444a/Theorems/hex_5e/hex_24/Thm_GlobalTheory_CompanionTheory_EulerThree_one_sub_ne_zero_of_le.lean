-- Prove2me | Theorems.hex_5e.hex_24.Thm_GlobalTheory_CompanionTheory_EulerThree_one_sub_ne_zero_of_le
-- name    : GlobalTheory.CompanionTheory.EulerThree.one_sub_ne_zero_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:22:40.79504+00:00
-- url     : https://prove2.me/theorems/5e245644-4e51-450b-b788-e53cfa7f9b36
-- title:
--   Euler Three: one sub ne zero of le
-- statement:
--   The Euler Three construction uses the one sub ne zero of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L23-L27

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

theorem GlobalTheory.CompanionTheory.EulerThree.one_sub_ne_zero_of_le {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) : 1 - x ≠ 0 := by sorry
