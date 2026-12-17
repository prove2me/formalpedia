-- Prove2me | Theorems.hex_ad.hex_d2.Thm_EqTransfers_lemma_5_1
-- name    : EqTransfers.lemma_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:03:45.518673+00:00
-- url     : https://prove2.me/theorems/add2c415-ab95-588b-b70c-449f430caa4b
-- title:
--   Lemma 5.1 — in polymatrix games (Compatibility) reduces to the pairwise bounds (5.1)
-- statement:
--   In a polymatrix game, for a mixed profile $\pi$ and a nonnegative payment plan $p$: (Compatibility) holds if and only if for every player $i$ and every $j\ne i$,
--   $$p_{i\to j}\le\mathbb E_{a\sim\pi}[U_i(a)]-\min_{\hat a_j\in A_j}\mathbb E_{a\sim\pi}[U_i(\hat a_j,a_{-j})].$$
--
--   Differences from the source:
--   - reading: polymatrix neighbour sets N(i) (p. 6), not said to exclude i → IsPolymatrix requires i ∉ N(i); reason: U_{i,j} is the two-player game between i and a neighbour j (p. 6), so j ≠ i
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma 5.1, p. 10

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Lemma 5.1** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Lemma 5.1, p. 10). Consider a polymatrix game and a nonnegative payment plan
`p`. Then (Compatibility) is satisfied if and only if for any player `i` and any `j ≠ i`,
`p_{i→j} ≤ E_{a∼π}[U_i(a)] − min_{â_j ∈ A_j} E_{a∼π}[U_i(â_j, a_{-j})]` (5.1).

**Formalization Note.** `π` is a mixed profile; (Compatibility) quantifies over every
`S_i ⊆ [N] ∖ {i}` with a joint pure deviation of `S_i` (`Compatibility`). -/
theorem lemma_5_1 (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V)
    (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π)
    (p : Fin N → Fin N → ℝ) (hp : IsPaymentPlan p) :
    Compatibility u π p ↔
      ∀ i j, j ≠ i → p i j ≤ AGT.expectedPayoff u π i - pairDevMin u π i j := by sorry

end EqTransfers
