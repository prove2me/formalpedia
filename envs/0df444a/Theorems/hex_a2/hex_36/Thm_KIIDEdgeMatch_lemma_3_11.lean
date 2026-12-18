-- Prove2me | Theorems.hex_a2.hex_36.Thm_KIIDEdgeMatch_lemma_3_11
-- name    : KIIDEdgeMatch.lemma_3_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:35.380602+00:00
-- url     : https://prove2.me/theorems/a2361a77-c83a-5f41-a4d1-bcd04efc8ef2
-- title:
--   Lemma 3.11 — E[w(k*)] ≥ (1 − o(1))·ϵ′·n with k* = ϵ′m/c(ρ, ϵ, ϵ′)
-- statement:
--   **Lemma 3.11.** Let $\rho\in[0,1]$, $\epsilon>0$ and $\epsilon'>0$ with $c(\rho,\epsilon,\epsilon')>0$. Then $\mathbb E[w(k^*)] \ge (1-o(1))\,\epsilon' n$, where $k^* = \epsilon' m/c(\rho,\epsilon,\epsilon')$: for every $\delta>0$ there is $N$ such that every type-graph with $\nu(G)\ge N$ and $\mathrm{LP}^*\ge(1-\epsilon)\nu(G)$, and every maximum matching $M^*$, have $\mathbb E[w(\lfloor k^*\rfloor)] \ge (1-\delta)\,\epsilon'\,\nu(G)$.
--
--   Differences from the source:
--   - reading: (1 − o(1)) → ∀ δ > 0, ∃ N, uniformly over type-graphs with ν(G) ≥ N and LP* ≥ (1 − ϵ)ν(G) and over M*; reason: o(1) is as n → ∞ with ρ, ϵ, ϵ′ fixed; the proof gives it explicitly as (1 − n^{−1/3})(1 − e/(ϵ′n^{1/3}))
--   - reading: any ϵ′ with c(ρ, ϵ, ϵ′) > 0 → ϵ′ > 0; reason: k* = ϵ′m/c is a number of rounds and the bound ϵ′n is a target weight; for ϵ′ < 0 and δ > 1 the statement fails
--   - encoding: k* = ϵ′m/c(ρ, ϵ, ϵ′) rounds → ⌊k*⌋ rounds; reason: k* is not an integer in general; rounding down loses less than one round, hence O(1) expected weight for fixed parameters because m ≥ n, which is absorbed by the source's o(n) term
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Lemma 3.11, p. 16 (PDF 17); proof pp. 25–26 (PDF 26–27)

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

universe u

namespace KIIDEdgeMatch

open Classical

/-- **Lemma 3.11** (arXiv:2606.16537v1, p. 16, PDF 17), Section 3.3: for any `ρ ∈ [0, 1]`, `ϵ > 0`
and `ϵ′ > 0` with `c(ρ, ϵ, ϵ′) > 0`, `E[w(k*)] ≥ (1 − o(1))·ϵ′·n` with `k* = ϵ′·m/c(ρ, ϵ, ϵ′)`
(`⌊k*⌋` rounds), the `o(1)` being as `n → ∞` uniformly over instances with `LP* ≥ (1 − ϵ)·n` and over
maximum matchings `M*`. -/
theorem lemma_3_11 (ρ ϵ ϵ' : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hϵ : 0 < ϵ) (hϵ' : 0 < ϵ')
    (hc : 0 < cConst ρ ϵ ϵ') :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E),
      N ≤ G.nu → (1 - ϵ) * G.nu ≤ G.LPstar → ∀ M : Finset E, G.IsMaxMatching M →
        (1 - δ) * ϵ' * G.nu ≤ G.expectList ⌊ϵ' * G.m / cConst ρ ϵ ϵ'⌋₊ (G.w M ρ) := by sorry

end KIIDEdgeMatch
