-- Prove2me | Theorems.hex_7d.hex_c3.Thm_EqTransfers_theorem_4_6
-- name    : EqTransfers.theorem_4_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:10:54.554482+00:00
-- url     : https://prove2.me/theorems/7dc3fcd3-ba8a-5b48-a6e6-a81472f7def9
-- title:
--   Theorem 4.6 — every SETE is a Nash equilibrium of the agent normal form of the Augmented Game
-- statement:
--   Let $(\pi,p)$ be a SETE of a finite game with utilities in $[0,1]$. Complete $(p,\pi)$ as in Section 4.3: after a unilateral Stage-1 change by player $i$ that reduces its payments to the recipients $S_i$, the players of $S_i$ play a joint pure action minimizing $\mathbb E_{a\sim\pi}[U_i(\hat a_{S_i},a_{-S_i})]$ and every other player follows $\pi$.
--
--   Such a completion exists, and every such completion, together with the Stage-1 profile $p$, is a Nash equilibrium of the agent normal form of the Augmented Game:
--
--   1. no Stage-1 agent gains by changing its payment vector;
--   2. no Stage-2 agent of any player gains by changing its mixed strategy at any history.
--
--   Differences from the source:
--   - reading: the Augmented Game (Definition 4.1, Figure 2) and its agent normal form (p. 6), described in prose → explicit model: Stage-2 strategies are functions of the observed Stage-1 profile; a payment is executed iff the recipient's Stage-2 mixed strategy equals its prescribed π_j; agents deviate one at a time (IsAgentNormalFormNE); reason: the paper gives no formal game tree; this is the reading of p. 7, footnote 2 and p. 9
--   - reading: every SETE is a Nash equilibrium of the agent normal form → the Section 4.3 completion exists and every such completion is an agent-normal-form Nash equilibrium; reason: the proof (p. 10) uses exactly the completed profile of Section 4.3; on path and after a pure increase the completion follows π, as the proof says
--   - encoding: Stage-1 vector (p_{i→j})_{j ≠ i} → a function Fin N → ℝ with a dummy own-index coordinate that does not affect payoffs; reason: Lean convention; the completion ignores the dummy coordinate
--   - encoding: players [N], finite action sets A_i → players Fin N, finite nonempty types S i (Δ_{A_i} nonempty), utilities in [0,1] as IsUnitGame; reason: Lean convention; same instances
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Theorem 4.6, p. 9

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE
import Definitions.hex_60.hex_c6.Def_EqTransfers_AugmentedGame

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Theorem 4.6** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Theorem 4.6, p. 9). Every SETE is a Nash equilibrium in the agent normal
form of the Augmented Game.

**Formalization Note.** For a SETE `(π, p)`, the completion described in Section 4.3 (p. 9) —
after a unilateral Stage-1 reduction by `i` of its payments to the recipients `S_i`, the players
of `S_i` play a joint pure action minimizing `E_{a∼π}[U_i(â_{S_i}, a_{-S_i})]` and everybody else
follows `π` — exists, and every such completion `cont` makes the Stage-1 profile `p` together
with `cont` a Nash equilibrium of the agent normal form (`IsAgentNormalFormNE`: no Stage-1 agent
and no Stage-2 agent at any history gains by a unilateral deviation). Stage-1 vectors carry a
dummy diagonal coordinate with no effect on payoffs. -/
theorem theorem_4_6 (u : Fin N → (∀ i, S i) → ℝ) (hU : IsUnitGame u)
    (π : ∀ i, S i → ℝ) (p : Fin N → Fin N → ℝ) (h : IsSETE u π p) :
    (∃ cont : ∀ i, (Fin N → Fin N → ℝ) → S i → ℝ, IsSection43Completion u π p cont) ∧
      ∀ cont : ∀ i, (Fin N → Fin N → ℝ) → S i → ℝ,
        IsSection43Completion u π p cont → IsAgentNormalFormNE u π p cont := by sorry

end EqTransfers
