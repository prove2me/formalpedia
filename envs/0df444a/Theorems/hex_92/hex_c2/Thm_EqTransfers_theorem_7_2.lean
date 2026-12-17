-- Prove2me | Theorems.hex_92.hex_c2.Thm_EqTransfers_theorem_7_2
-- name    : EqTransfers.theorem_7_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:04:54.851319+00:00
-- url     : https://prove2.me/theorems/92c29349-7db1-5409-8615-fcb803dea213
-- title:
--   Theorem 7.2 — every M-SETE is an NE of the binding-offer game; Σ E[U_i] ≥ Σ v_i suffices for support
-- statement:
--   In a finite game with utilities in $[0,1]$:
--
--   1. A minimax punishment system exists (after a decline by $i$, the others' product profile attains $v_i$). For every M-SETE $(\pi,\tau)$ and every such system, all players accepting is a Nash equilibrium of the augmented game induced by the binding-offer mechanism: no player gains by declining and playing any mixed strategy.
--   2. For every profile $\pi$ with $\sum_i\mathbb E_{a\sim\pi}[U_i(a)]\ge\sum_iv_i$ (7.3) there is $\tau\in\mathbb R^N$ such that $(\pi,\tau)$ is an M-SETE.
--
--   Differences from the source:
--   - reading: Nash equilibrium of the augmented game induced by the binding-offer mechanism (pp. 21–22, Figure 3), described in prose → IsBindingOfferNE with a minimax punishment system: accept = pay τ_i and play π_i; decline = play any σ_i against the punishing profile; existence of a minimax punishment system is asserted too; reason: the paper takes the continuation after a decline to be a minimizing profile of v_i (p. 21); declining is the only unilateral deviation from accepting a binding offer
--   - encoding: players [N], finite action sets A_i → players Fin N, finite nonempty types S i (Δ_{A_i} nonempty), utilities in [0,1] as IsUnitGame; reason: Lean convention; same instances
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Theorem 7.2, p. 22

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_3a.hex_f9.Def_EqTransfers_Mediated

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Theorem 7.2** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Theorem 7.2, p. 22). Any M-SETE `(π, τ)` is a Nash equilibrium of the
augmented game induced by the binding-offer mechanism, not merely of its agent normal form.
Moreover, for any strategy profile `π` with `∑_i E_{a∼π}[U_i(a)] ≥ ∑_i v_i` (7.3), there exists a
payment plan `τ ∈ ℝ^N` such that `(π, τ)` is an M-SETE.

**Formalization Note.** Any finite game with utilities in `[0,1]` (Remark 7.7). The first clause:
a minimax punishment system (each punishing profile attains `v_i`) exists, and for every such
system all players accepting `(π, τ)` is a Nash equilibrium of the binding-offer game
(`IsBindingOfferNE`: no player gains by declining and playing any mixed strategy). -/
theorem theorem_7_2 (u : Fin N → (∀ i, S i) → ℝ) (hU : IsUnitGame u) :
    (∀ (π : ∀ i, S i → ℝ) (τ : Fin N → ℝ), IsMSETE u π τ →
      (∃ pun : Fin N → (∀ j, S j → ℝ), IsMinimaxPunishment u pun) ∧
        ∀ pun : Fin N → (∀ j, S j → ℝ), IsMinimaxPunishment u pun →
          IsBindingOfferNE u π τ pun) ∧
    ∀ π : ∀ i, S i → ℝ, AGT.IsMixedProfile π →
      ∑ i, indepValue u i ≤ ∑ i, AGT.expectedPayoff u π i →
        ∃ τ : Fin N → ℝ, IsMSETE u π τ := by sorry

end EqTransfers
