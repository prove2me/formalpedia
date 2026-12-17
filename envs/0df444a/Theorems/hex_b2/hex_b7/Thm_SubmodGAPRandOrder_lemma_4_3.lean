-- Prove2me | Theorems.hex_b2.hex_b7.Thm_SubmodGAPRandOrder_lemma_4_3
-- name    : SubmodGAPRandOrder.lemma_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:02.975209+00:00
-- url     : https://prove2.me/theorems/b2b74ddf-5eaa-57b2-8f29-c68c064c0a0e
-- title:
--   Lemma 4.3 — an offline vertex is uncovered after round ℓ−1 with probability ≥ Π_{k=t+1}^{ℓ−1}(1 − 1/k)
-- statement:
--   Run Algorithm 3 with sampling length $t$ and a fractional $\beta$-approximate matching subroutine. Let $\ell\in\{t+1,\dots,n\}$ and $Q_{\ell-1}\subset[n]$ with $|Q_{\ell-1}|=\ell-1$ be arbitrary. Conditioned on the vertices revealed in the first $\ell-1$ rounds being $Q_{\ell-1}$, for every $v\in V$
--   $$\mathbb P\big[v\text{ is not covered by }M\text{ after round }\ell-1\ \big|\ Q_{\ell-1}\big]\ge\prod_{k=t+1}^{\ell-1}\Big(1-\frac1k\Big).$$
--
--   Differences from the source:
--   - encoding: f : 2^E → ℝ normalized monotone submodular on the edge set → f on all sets of pairs U × V, normalized monotone submodular; matchings and fractional matchings use only edges of E; reason: every such f on 2^E extends by S ↦ f(S ∩ E); only values on edge sets are used
--   - reading: β, "the approximation" (range not stated) → 0 ≤ β ≤ 1; reason: β is the approximation ratio of a maximization subroutine; α = β(…) must lie in [0, 1] (p. 7)
--   - generalization: F(x̃(Q_ℓ)) ≥ β f(x*(Q_ℓ)) for the computed x̃ (p. 7) → E_x̃[F(x̃(Q))] ≥ β f(x*(Q)) over the subroutine's randomness, for every Q; reason: the proofs use only the expectation (pp. 9–11); the pointwise guarantee implies it, so the paper's subroutines are covered
--   - encoding: "potentially randomized computation" of x̃(Q_ℓ) using only the revealed items Q_ℓ → the law of x̃(Q) is a probability mass function depending only on the set Q and on the instance restricted to Q (IsLocal); reason: a randomized computation draws countably many outcomes; locality is the online-information clause of p. 7
--   - generalization: sampling length ⌊n/e^{2−√2}⌋ of Algorithm 3 → any sampling length t ∈ ℕ; reason: the analysis treats t as a parameter (p. 15); t = ⌊n/e^{2−√2}⌋ is an instance
--   - encoding: P[A | Q_{ℓ−1}] for a fixed (ℓ−1)-set Q_{ℓ−1} → P[A ∧ Q_{ℓ−1} = Q] compared with (bound) · P[Q_{ℓ−1} = Q]; reason: same statement; the conditioning event has positive probability
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma 4.3, pp. 15–16

import Mathlib
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms
import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching

namespace SubmodGAPRandOrder

/-- **Lemma 4.3** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma 4.3, pp. 15–16). Run Algorithm 3 with sampling length `t` and a
fractional `β`-approximate matching subroutine. Let `ℓ ∈ {t+1, …, n}` and `Q_{ℓ−1} ⊂ [n]` with
`|Q_{ℓ−1}| = ℓ − 1`. Conditioned on the vertices revealed in the first `ℓ − 1` rounds being
`Q_{ℓ−1}`, every offline vertex `v` is not covered by `M` after round `ℓ − 1` with probability at
least `∏_{k=t+1}^{ℓ−1} (1 − 1/k)`.

**Formalization Note.** Probabilities are over `matchRunDist G msub t`; the conditional bound
`P[A | Q_{ℓ−1}] ≥ s` is written `s · P[Q_{ℓ−1} = Q] ≤ P[A ∩ {Q_{ℓ−1} = Q}]`. "Not covered by `M`
after round `ℓ − 1`" is: no edge of `alg3State t π v (ℓ − 1)` has offline end `v`. The sampling
length `t` is arbitrary (the paper's analysis parameter, p. 15). The subroutine `msub` is a fractional `β`-approximate matching
subroutine (`IsMatchApproxSubroutine`: local, a fractional matching on `Q ∪ V`,
`E[F(x̃(Q))] ≥ β f(M*(Q))`), `0 ≤ β ≤ 1`. -/
theorem lemma_4_3 {n p : ℕ} (G : MatchingInstance n p) (msub : MatchSubroutine n p) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hmsub : IsMatchApproxSubroutine msub β) (t ℓ : ℕ)
    (hℓ : t + 1 ≤ ℓ ∧ ℓ ≤ n) (Q : Finset (Fin n)) (hQ : Q.card = ℓ - 1) (v : Fin p) :
    (∏ k ∈ Finset.Ico (t + 1) ℓ, (1 - (1 : ℝ) / k)) *
        prob (matchRunDist G msub t) (fun r => revealed r.1 (ℓ - 1) = Q) ≤
      prob (matchRunDist G msub t)
        (fun r => (∀ e ∈ alg3State t r.1 r.2.2 (ℓ - 1), e.2 ≠ v) ∧
          revealed r.1 (ℓ - 1) = Q) := by sorry

end SubmodGAPRandOrder
