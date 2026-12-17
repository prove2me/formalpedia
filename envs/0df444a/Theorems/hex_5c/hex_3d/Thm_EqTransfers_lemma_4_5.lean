-- Prove2me | Theorems.hex_5c.hex_3d.Thm_EqTransfers_lemma_4_5
-- name    : EqTransfers.lemma_4_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:11:05.206547+00:00
-- url     : https://prove2.me/theorems/5c3d85c7-01de-5f50-b195-63fd291207f1
-- title:
--   Lemma 4.5 — Table 3: the unique welfare-optimal profile is not supportable as an NE of the Augmented Game
-- statement:
--   The two-player game of Table 3 (p. 29), with $(C,C)\mapsto(0.6,0.6)$, $(C,D)\mapsto(0.4,0.55)$, $(D,C)\mapsto(1,0)$ and $(D,D)\mapsto(0.5,0.5)$, has utilities in $[0,1]$. It has a unique socially optimal mixed profile $\pi$, and $\pi$ cannot be supported by any payment plan as a Nash equilibrium of the Augmented Game: for every nonnegative payment plan $p$ and every Stage-2 continuation that plays $\pi$ after $p$, some player has a profitable deviation, changing its Stage-1 payments and its Stage-2 strategy map jointly.
--
--   Differences from the source:
--   - generalization: there exists a two-player game with this property → the property for the paper's own witness, the Table 3 game; reason: naming the witness implies the existence claim
--   - reading: Nash equilibrium of the Augmented Game, described in prose (Definition 4.1, Figure 2) → IsAugmentedNE: valid Stage-1 plan and continuation, π played after p, no profitable joint change of a player's Stage-1 vector and Stage-2 map; reason: the paper gives no formal game tree; same model as Theorem 4.6
--   - encoding: unique socially optimal strategy profile → π maximizes SW over mixed profiles and every mixed profile with the same SW equals π; reason: definition of unique maximizer
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma 4.5, p. 9

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE
import Definitions.hex_60.hex_c6.Def_EqTransfers_AugmentedGame

namespace EqTransfers

open Finset

/-- **Lemma 4.5** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Lemma 4.5, p. 9). There exists a two-player game whose unique socially
optimal strategy profile cannot be supported by any payment plan as a Nash equilibrium of
Augmented Game.

**Formalization Note.** The game is the paper's own witness, Table 3 (p. 29), `table3Utility`
(two players, two actions each, utilities in `[0,1]`). The statement asserts that it is a game
with utilities in `[0,1]`, that it has a socially optimal profile `π` (maximizing `SW` over all
mixed profiles) which is the unique maximizer, and that for every nonnegative payment plan `p`
and every valid Stage-2 continuation `cont`, `(π, p)` is not supported by `cont` as a Nash
equilibrium of the Augmented Game (`IsAugmentedNE`). -/
theorem lemma_4_5 :
    IsUnitGame table3Utility ∧
      ∃ π : Fin 2 → Fin 2 → ℝ, AGT.IsMixedProfile π ∧
        (∀ π' : Fin 2 → Fin 2 → ℝ, AGT.IsMixedProfile π' →
          socialWelfare table3Utility π' ≤ socialWelfare table3Utility π) ∧
        (∀ π' : Fin 2 → Fin 2 → ℝ, AGT.IsMixedProfile π' →
          socialWelfare table3Utility π' = socialWelfare table3Utility π → π' = π) ∧
        ∀ (p : Fin 2 → Fin 2 → ℝ) (cont : ∀ _i : Fin 2, (Fin 2 → Fin 2 → ℝ) → Fin 2 → ℝ),
          ¬ IsAugmentedNE table3Utility π p cont := by sorry

end EqTransfers
