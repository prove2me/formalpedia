-- Prove2me | Theorems.hex_88.hex_da.Thm_GeneralSocialAgents_no_pure_nash_11_20
-- name    : GeneralSocialAgents.no_pure_nash_11_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:37.483643+00:00
-- url     : https://prove2.me/theorems/88daf013-a99b-53d4-bb8e-c4189682304d
-- title:
--   §3.1 — the 11-20 game has no pure-strategy Nash equilibrium
-- statement:
--   In the 11-20 money request game: (1) no pure profile $(a,b)$ is a Nash equilibrium; (2) against any request $b>11$, a request $a$ is a best response (of either player) if and only if $a=b-1$; (3) if the other player requests $11$, requesting $11$ earns strictly less than every other request $a\ne11$.
--
--   Differences from the source:
--   - reading: "if the other player chooses 11, also selecting 11 is strictly dominated by every other strategy" → against the opponent's 11, requesting 11 earns strictly less than every other request; reason: 11 is not strictly dominated in the game-theoretic sense (against 12 it earns 31, the unique best reply); the sentence is conditioned on the opponent's 11
-- source:
--   arXiv:2508.17407v5, §3.1, p. 13 (PDF 14)

import Definitions.hex_dc.hex_5c.Def_GeneralSocialAgents_moneyRequestGame

namespace GeneralSocialAgents

/-- §3.1, p. 13 (PDF 14): "the 11-20 game does not have a pure strategy Nash equilibrium. The
best response to any choice greater than 11 is to undercut the opponent by 1. But if the other
player chooses 11, also selecting 11 is strictly dominated by every other strategy."
(1) No pure profile is a Nash equilibrium. (2) Against any request `b > 11`, an action is a best
response (for either player) iff it equals `b − 1`. (3) Against the other player's `11`,
requesting `11` earns strictly less than every other request. -/
theorem no_pure_nash_11_20 :
    (∀ a b : Request, ¬ moneyRequestGame.IsPureNashEquilibrium a b) ∧
    (∀ a b : Request, 11 < b.val →
      (moneyRequestGame.IsBestResponse₁ a b ↔ a.val + 1 = b.val) ∧
      (moneyRequestGame.IsBestResponse₂ b a ↔ a.val + 1 = b.val)) ∧
    (∀ a b : Request, b.val = 11 → a.val ≠ 11 →
      moneyRequestGame.u₁ b b < moneyRequestGame.u₁ a b) := by sorry

end GeneralSocialAgents
