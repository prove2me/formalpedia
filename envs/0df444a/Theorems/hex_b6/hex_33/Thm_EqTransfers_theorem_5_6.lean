-- Prove2me | Theorems.hex_b6.hex_33.Thm_EqTransfers_theorem_5_6
-- name    : EqTransfers.theorem_5_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:03:38.345425+00:00
-- url     : https://prove2.me/theorems/b6331723-d677-50d5-8f1c-b85807e44e85
-- title:
--   Theorem 5.6 — projected gradient ascent on social welfare finds a 3√(2N/(ηT))-approximate SETE in polymatrix games
-- statement:
--   In a polymatrix game with utilities in $[0,1]$, run (5.3) from uniform strategies with learning rate $0<\eta\le\frac{1}{2NA}$, $A=\max_i|A_i|$. For every $T\ge1$ there is $t^*\in\{1,\dots,T\}$ such that $(\pi^{(t^*)},p^{(t^*)})$, with $p^{(t)}_{i\to j}=\mathbb E_{a\sim\pi^{(t)}}[U_i(a)]-\min_{\hat a_j}\mathbb E_{a\sim\pi^{(t)}}[U_i(\hat a_j,a_{-j})]$, satisfies (Compatibility) and, for every player $i$,
--   $$\max_{\hat a_i\in A_i}\mathbb E_{a\sim\pi^{(t^*)}}[U_i(\hat a_i,a_{-i})]-\Big(\mathbb E_{a\sim\pi^{(t^*)}}[U_i(a)]+\sum_{j\ne i}p^{(t^*)}_{j\to i}\Big)\le3\sqrt{\frac{2N}{\eta T}}.$$
--
--   Differences from the source:
--   - reading: polymatrix neighbour sets N(i) (p. 6), not said to exclude i → IsPolymatrix requires i ∉ N(i); reason: U_{i,j} is the two-player game between i and a neighbour j (p. 6), so j ≠ i
--   - encoding: max over â_i ∈ A_i of a quantity ≤ a bound → the bound for every â_i; reason: equivalent over a finite nonempty set
--   - encoding: “η > 0 is the learning rate” (p. 13), η ≤ 1/(2NA) → hypotheses 0 < η and η ≤ 1/(2NA); reason: the standing assumption of (5.3) made explicit
--   - encoding: t* ∈ [T] → t ∈ Finset.Icc 1 T; reason: Lean convention
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Theorem 5.6, p. 14

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE
import Definitions.hex_ca.hex_e2.Def_EqTransfers_PGA

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Theorem 5.6** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Theorem 5.6, p. 14). Consider the projected-gradient iteration (5.3) in a
polymatrix game, started from uniform strategies. For any `T ≥ 1` and learning rate
`0 < η ≤ 1/(2NA)` there is `t* ∈ [T]` such that `(π^(t*), p^(t*))` satisfies (Compatibility) and,
for every player `i`,
`max_{â_i} E_{a∼π^(t*)}[U_i(â_i, a_{-i})] − (E_{a∼π^(t*)}[U_i(a)] + ∑_{j≠i} p^(t*)_{j→i}) ≤ 3√(2N/(ηT))`.

**Formalization Note.** `π^(t) = pgaIter u η t` (uniform `π^(1)`, steps
`Proj_{Δ_{A_i}}(π_i + η u_i)`), `p^(t)_{i→j} = transferPayment u π^(t) i j`; `A = maxActions S`;
`t* ∈ [T]` is `t ∈ Finset.Icc 1 T`; the maximum over `â_i` is written as "for every `â_i`".
`η > 0` is the paper's standing "η > 0 is the learning rate" (p. 13). -/
theorem theorem_5_6 (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V)
    (T : ℕ) (hT : 1 ≤ T) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ 1 / (2 * (N : ℝ) * (maxActions S : ℝ))) :
    ∃ t ∈ Finset.Icc 1 T,
      Compatibility u (pgaIter u η t) (transferPayment u (pgaIter u η t)) ∧
      ∀ i (c : S i),
        AGT.expectedPayoff u (unilDev (pgaIter u η t) i c) i -
            (AGT.expectedPayoff u (pgaIter u η t) i +
              ∑ j ∈ univ.erase i, transferPayment u (pgaIter u η t) j i) ≤
          3 * Real.sqrt (2 * (N : ℝ) / (η * (T : ℝ))) := by sorry

end EqTransfers
