-- Prove2me | Theorems.hex_d8.hex_0d.Thm_StreamDQI_lemma_6_1
-- name    : StreamDQI.lemma_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:46.601251+00:00
-- url     : https://prove2.me/theorems/d80d5831-e52a-5b84-a2a0-0ebcf96ab6cf
-- title:
--   Lemma 6.1 (p. 25): multiparty communication lower bound from Hermite list recovery
-- statement:
--   There is an absolute $c>0$ such that for $\alpha\in(3/4,1]$, $A>0$ and primes $q\ge q_0(\alpha,A)$: with $h=\ln n$, $k=\lceil h\rceil$ parties each holding at most $\lceil n/k\rceil$ rows and $\zeta=2\alpha-1-10/\ln q$, if $C_H$ is $(\zeta,T,L)$-list-recoverable with $T\ge2n$, $L\ge1$ and $\log_2L\le An/h^3$, then every randomized public-blackboard protocol $\Pi$ that outputs an $\alpha$-approximate maximizer with probability at least $2/3$ over $S\sim\mu$ and its coins has worst-case cost $|\Pi|\ge cT/h^2-\ell n\log_2q/c$.
--
--   Differences from the source:
--   - generalization: there is an input distribution → the distribution µ (independent uniform lists of size (|Σ| − 1)/2); reason: the proof's distribution is µ; naming it is stronger
--   - generalization: parties hold consecutive row blocks of size at most ⌈n/k⌉ → any assignment of rows to the k parties with at most ⌈n/k⌉ rows each; reason: consecutive blocks are a special case; the proof uses only the size bound
--   - encoding: a (randomized) communication protocol Π with worst-case cost |Π| → a distribution over deterministic binary blackboard protocols, every protocol in its support of depth ≤ s; reason: public and private coins are fixed by sampling a deterministic protocol
--   - encoding: log L ≤ An/h³ (L a list size) → 1 ≤ L and log₂ L ≤ A·n/(ln n)³; reason: log L is only defined for L ≥ 1, and L ≥ 1 already follows from (ζ,T,L)-list-recoverability with T ≥ 2n: the family F_i = {0} has Σ|F_i| = n ≤ T and contains the zero codeword, which agrees on n ≥ ⌈ζn⌉ coordinates (ζ ≤ 1)
-- source:
--   arXiv:2610.01902v2, Lemma 6.1, p. 25

import Mathlib
import Definitions.hex_f4.hex_67.Def_StreamDQI_Protocols

set_option autoImplicit false

namespace StreamDQI

/-- **Lemma 6.1** (arXiv:2610.01902v2, p. 25). Let `h = ln n`, `k = ⌈h⌉` parties holding blocks of
at most `⌈n/k⌉` rows, `ζ = 2α − 1 − 10/ln q`. Suppose `C_H` is `(ζ, T, L)`-list-recoverable with
`T ≥ 2n` and `log L ≤ A n/h³` for some `A > 0`. For `q ≥ Ω_{α,A}(1)` there is an input
distribution (namely `µ`) such that any communication protocol `Π` giving an `α`-approximation
with probability at least `2/3` over the distribution has `|Π| ≥ c T/h² − ℓ n log q / c`, where
`c > 0` is an absolute constant. Protocols are randomized (distributions over deterministic
public-blackboard protocols, covering public and private coins) with worst-case cost `|Π|`. -/
theorem lemma_6_1 : ∃ c : ℝ, 0 < c ∧ ∀ α A : ℝ, 3 / 4 < α → α ≤ 1 → 0 < A →
    ∃ q₀ : ℕ, ∀ (ℓ q : ℕ) [Fact q.Prime], 1 ≤ ℓ → q₀ ≤ q →
      ∀ (T : ℝ) (L : ℕ), 2 * ((q : ℝ) - 1) ≤ T → 1 ≤ L →
        Real.logb 2 L ≤ A * ((q : ℝ) - 1) / Real.log ((q : ℝ) - 1) ^ 3 →
        IsListRecoverable (hermiteCode (ℓ := ℓ) (Kdim q ℓ) (evalPt q)) (zetaOf α q) T L →
        ∀ owner : Fin (q - 1) → Fin (numParties q),
          (∀ a, (Finset.univ.filter fun i => owner i = a).card ≤
            ⌈((q : ℝ) - 1) / (numParties q : ℝ)⌉₊) →
        ∀ (Pi : PMF (BProt (numParties q) (ListInput q ℓ (numParties q) owner)
            (Fin (Kdim q ℓ) → ZMod q))) (s : ℝ),
          (∀ P ∈ Pi.support, (P.depth : ℝ) ≤ s) → 2 / 3 ≤ protSuccess owner α Pi →
            c * T / Real.log ((q : ℝ) - 1) ^ 2 - (ℓ : ℝ) * ((q : ℝ) - 1) * Real.logb 2 q / c ≤ s := by sorry

end StreamDQI
