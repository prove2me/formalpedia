-- Prove2me | Theorems.hex_93.hex_3a.Thm_EqTransfers_theorem_6_1
-- name    : EqTransfers.theorem_6_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:19:03.113485+00:00
-- url     : https://prove2.me/theorems/933a1300-6cc0-5fce-bde6-50dd171719a9
-- title:
--   Theorem 6.1 — Algorithm 1 reaches an expected 18√(N/(4ηT) + ηN⁴A³/(2γ) + 4N⁴A²γ)-approximate SETE, O(T^{−1/6})
-- statement:
--   Run Algorithm 1 on a polymatrix game with a symmetric neighbour relation, with $T\ge1$, $\gamma\in(0,1]$ and $0<\eta\le\frac1{2NA}$. Let $p^{(t)}_{i\to j}=\mathbb E_{a\sim\pi^{(t)}}[U_i(a)]-\min_{\hat a_j}\mathbb E_{a\sim\pi^{(t)}}[U_i(\hat a_j,a_{-j})]$ (6.4).
--
--   There is $t^*\in[T]$ such that $(\pi^{(t^*)},p^{(t^*)})$ satisfies (Compatibility) along every run, and for every player $i$
--   $$\mathbb E\Big[\max_{\hat a_i}\mathbb E_{a\sim\pi^{(t^*)}}[U_i(\hat a_i,a_{-i})]-\Big(\mathbb E_{a\sim\pi^{(t^*)}}[U_i(a)]+\sum_{j\ne i}p^{(t^*)}_{j\to i}\Big)\Big]\le18\sqrt{\frac{N}{4\eta T}+\frac{\eta}{2\gamma}N^4A^3+4N^4A^2\gamma}.$$
--   The outer expectation is over the sampled actions $a^{(1)},\dots,a^{(T)}$.
--
--   Moreover, fix any $0<c\le\frac1{2NA}$. There is a constant $C$, depending only on $N$, the action sets and $c$, such that for every such game and every $T\ge1$, the run with $\gamma=T^{-1/3}$ and $\eta=cT^{-2/3}$ has a $t^*\in[T]$ with the same Compatibility property and expected exploitability at most $C\,T^{-1/6}$ for every player: this is the $O(T^{-1/6})$ clause.
--
--   Differences from the source:
--   - reading: Section 6 polymatrix game with no stated convention on the neighbour relation → IsSymmetricNbr: j ∈ N(i) ↔ i ∈ N(j); reason: Algorithm 1 sends p̃_{j→i} only along j's own edges but player i sums p̃_{j→i} over j ∈ N(i), and the proofs of Lemmas 6.2–6.3 (pp. 33–34) use U_{j,i} for j ∈ N(i); Lemma B.1 and Appendix D take neighbourhoods of undirected graphs. Excluded: directed polymatrix games, each equivalent to a symmetric one by adding zero-utility edges
--   - reading: polymatrix neighbour sets N(i) (p. 6), not said to exclude i → IsPolymatrix requires i ∉ N(i); reason: U_{i,j} is the two-player game between i and a neighbour j (p. 6), so j ≠ i
--   - reading: Algorithm 1's box does not state π^(1) → π^(1) uniform, as in (5.3); reason: Section 6 builds on (5.3) (p. 13), which initializes uniformly
--   - encoding: O(T^{−1/6}) for γ = T^{−1/3}, η = cT^{−2/3} → ∃ C chosen before the game and T, bound C·T^{−1/6} for every T ≥ 1; reason: the meaning of O(·) with constants depending on N, A, c; (6.5) gives C = 18√(N/(4c) + cN⁴A³/2 + 4N⁴A²)
--   - encoding: (Compatibility) of the random pair (π^(t*), p^(t*)); expectation over a^(1..T) → Compatibility along every history w; alg1Expect; reason: Compatibility holds surely by the definition of p^(t)
--   - encoding: η the learning rate, c a constant → hypotheses 0 < η and 0 < c; reason: standing assumption η > 0 (p. 13)
--   - encoding: max over â_i ∈ A_i of a quantity ≤ a bound → the bound for every â_i; reason: equivalent over a finite nonempty set
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Theorem 6.1, p. 17

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE
import Definitions.hex_ca.hex_e2.Def_EqTransfers_PGA
import Definitions.hex_2e.hex_05.Def_EqTransfers_Algorithm1

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Theorem 6.1** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Theorem 6.1, p. 17). Consider Algorithm 1. For any `T ≥ 1`, `γ ∈ (0,1]` and
`η ≤ 1/(2NA)`, with `p^(t)_{i→j} := E_{a∼π^(t)}[U_i(a)] − min_{â_j} E_{a∼π^(t)}[U_i(â_j, a_{-j})]`
(6.4), there exists `t* ∈ [T]` such that `(π^(t*), p^(t*))` satisfies (Compatibility) and, for
every `i`, `E[max_{â_i} E_{a∼π^(t*)}[U_i(â_i, a_{-i})] − (E_{a∼π^(t*)}[U_i(a)] + ∑_{j≠i} p^(t*)_{j→i})]
≤ 18√(N/(4ηT) + (η/(2γ))N⁴A³ + 4N⁴A²γ)` (6.5), the expectation over the sampling of
`a^(1), …, a^(T)`. Taking `γ = T^{-1/3}` and `η = cT^{-2/3}` for any constant `c ≤ 1/(2NA)`, the
same quantity is `O(T^{-1/6})`.

**Formalization Note.** Polymatrix game with a symmetric neighbour relation (Section 6);
`π^(t) = alg1Pi … T w t` along the history `w`, uniform `π^(1)`; `E` is `alg1Expect`; the maximum
over `â_i` is the `⨆` over the finite nonempty `S i` inside the expectation; `t*` is chosen
before the expectation; (Compatibility) holds along every history. `η > 0` is the standing
"learning rate" assumption. `O(T^{-1/6})` is encoded as: for every `0 < c ≤ 1/(2NA)` there is a
constant `C` (depending only on `N`, the action sets and `c`, chosen before the game and `T`)
such that for every polymatrix game and every `T ≥ 1` the run with `γ = T^{-1/3}`,
`η = cT^{-2/3}` has such a `t*` with bound `C·T^{-1/6}`. -/
theorem theorem_6_1 :
    (∀ (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
        (V : ∀ i j, S i → S j → ℝ), IsPolymatrix u nbr V → IsSymmetricNbr nbr →
      ∀ (T : ℕ), 1 ≤ T → ∀ (γ η : ℝ), 0 < γ → γ ≤ 1 → 0 < η →
        η ≤ 1 / (2 * (N : ℝ) * (maxActions S : ℝ)) →
        ∃ t ∈ Finset.Icc 1 T,
          (∀ w : Fin T → (∀ i, S i),
            Compatibility u (alg1Pi nbr V η γ T w t)
              (transferPayment u (alg1Pi nbr V η γ T w t))) ∧
          ∀ i : Fin N,
            alg1Expect nbr V η γ T (fun w =>
              ⨆ c : S i,
                (AGT.expectedPayoff u (unilDev (alg1Pi nbr V η γ T w t) i c) i -
                  (AGT.expectedPayoff u (alg1Pi nbr V η γ T w t) i +
                    ∑ j ∈ univ.erase i, transferPayment u (alg1Pi nbr V η γ T w t) j i))) ≤
              18 * Real.sqrt ((N : ℝ) / (4 * η * (T : ℝ)) +
                η / (2 * γ) * (N : ℝ) ^ 4 * (maxActions S : ℝ) ^ 3 +
                4 * (N : ℝ) ^ 4 * (maxActions S : ℝ) ^ 2 * γ)) ∧
    (∀ c : ℝ, 0 < c → c ≤ 1 / (2 * (N : ℝ) * (maxActions S : ℝ)) →
      ∃ C : ℝ, ∀ (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
          (V : ∀ i j, S i → S j → ℝ), IsPolymatrix u nbr V → IsSymmetricNbr nbr →
        ∀ (T : ℕ), 1 ≤ T →
          ∃ t ∈ Finset.Icc 1 T,
            (∀ w : Fin T → (∀ i, S i),
              Compatibility u
                (alg1Pi nbr V (c * (T : ℝ) ^ (-(2 : ℝ) / 3)) ((T : ℝ) ^ (-(1 : ℝ) / 3)) T w t)
                (transferPayment u
                  (alg1Pi nbr V (c * (T : ℝ) ^ (-(2 : ℝ) / 3)) ((T : ℝ) ^ (-(1 : ℝ) / 3)) T w t))) ∧
            ∀ i : Fin N,
              alg1Expect nbr V (c * (T : ℝ) ^ (-(2 : ℝ) / 3)) ((T : ℝ) ^ (-(1 : ℝ) / 3)) T
                (fun w =>
                  ⨆ c' : S i,
                    (AGT.expectedPayoff u (unilDev (alg1Pi nbr V (c * (T : ℝ) ^ (-(2 : ℝ) / 3))
                        ((T : ℝ) ^ (-(1 : ℝ) / 3)) T w t) i c') i -
                      (AGT.expectedPayoff u (alg1Pi nbr V (c * (T : ℝ) ^ (-(2 : ℝ) / 3))
                          ((T : ℝ) ^ (-(1 : ℝ) / 3)) T w t) i +
                        ∑ j ∈ univ.erase i, transferPayment u (alg1Pi nbr V
                          (c * (T : ℝ) ^ (-(2 : ℝ) / 3)) ((T : ℝ) ^ (-(1 : ℝ) / 3)) T w t) j i))) ≤
                C * (T : ℝ) ^ (-(1 : ℝ) / 6)) := by sorry

end EqTransfers
