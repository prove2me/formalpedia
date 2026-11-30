-- Prove2me | Theorems.hex_6c.hex_07.Thm_GlobalTheory_CompanionTheory_AbelFlag_abel_summation_flag
-- name    : GlobalTheory.CompanionTheory.AbelFlag.abel_summation_flag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:39:43.302125+00:00
-- url     : https://prove2.me/theorems/6c0726a1-2d43-5fc0-8161-253e80d0f629
-- title:
--   Abel Flag: abel summation flag
-- statement:
--   The Abel Flag construction uses the abel summation flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FibrePowerMapOfTotalSpacesIsPullback.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FibrePowerMapOfTotalSpacesIsPullback.lean#L8-L23

import Mathlib
import Definitions.hex_8c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FibrePowerMapOfTotalSpacesIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbelFlag

theorem GlobalTheory.CompanionTheory.AbelFlag.abel_summation_flag : ∀ (n : ℕ) (a : Fin (n + 1) → ℝ) (d : Fin (n + 2) → ℝ), d 0 = 0 →
    -(∑ i : Fin (n + 1), a i * (d i.succ - d i.castSucc)) =
      (∑ i : Fin n, (a i.castSucc - a i.succ) * (-d i.succ.castSucc))
        + a (Fin.last n) * (-d (Fin.last (n + 1))) := by sorry
