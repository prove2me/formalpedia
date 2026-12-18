-- Prove2me | Theorems.hex_94.hex_a6.Thm_SellSuppInfo_confirm_or_correct_value_bound
-- name    : SellSuppInfo.confirm_or_correct_value_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:00:15.432006+00:00
-- url     : https://prove2.me/theorems/94a62568-3e71-5956-816d-5cf6c6dcb801
-- title:
--   Other types’ valuations of a confirm-or-correct signal
-- statement:
--   Assume matching utility. If $\sigma$ confirms or corrects the action selected after observing $\pi$, then every private signal $\tau$ satisfies $$V(\sigma\mid\tau)\le\bar U-U(\pi).$$ The bound makes it possible to screen buyers at their full-information prices.
-- source:
--   Skënderaj, Selling Supplemental Information, https://arxiv.org/pdf/2511.14103v3, proof of Theorem 1, Step 2, pp. 35–36, equation (20).

import Definitions.hex_a4.hex_dc.Def_SellSuppInfo_ConfirmOrCorrect
open SellSuppInfo

theorem SellSuppInfo.confirm_or_correct_value_bound {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A) (hmatch : MatchingUtility D) (a : Set (Ω × unitInterval) → A) (ha : IsInterimSelection D a) (π σ τ : Signal Ω) (hc : IsConfirmOrCorrect D a π σ) : V D σ τ ≤ Ubar D - U D π := by sorry
