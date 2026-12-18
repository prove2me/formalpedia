-- Prove2me | Theorems.hex_68.hex_5a.Thm_RandRegSparse_theorem_4_3
-- name    : RandRegSparse.theorem_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:44:46.06849+00:00
-- url     : https://prove2.me/theorems/685a2cfd-8717-597c-a947-0ed46ab4ba72
-- title:
--   Theorem 4.3 — random $d$-regular graphs are optimally sparse for middle-mile transportation
-- statement:
--   Fix $p\in(0,1)$, $q=1-p$, and suppose $D\sim\mathcal D_p$.
--
--   **(a) $\epsilon$-fractional loss.** There are constants $\epsilon_0,c>0$ such that for every $0<\epsilon<\epsilon_0$ and every integer $d\ge\frac{\log(1/\epsilon)+c\epsilon\log^2(1/\epsilon)}{\log(1/q)}$, a random $G\sim G(n,d)$ satisfies $\lim_{n\to\infty}P_G\{L(G)\le\epsilon n\}=1$ (along $n$ with $nd$ even).
--
--   **(b) Constant loss.** For every $\delta>0$ there are $C>0$ and $N$ such that for all $n\ge N$ and every integer $d\ge\frac{(1+\delta)\log n}{\log(1/q)}$ with $nd$ even, $E_G[L(G)]\le Cn^{-\delta/8}$, and consequently $P_G\{L(G)\le n^{-\delta/16}\}\ge1-Cn^{-\delta/16}$.
--
--   Differences from the source:
--   - reading: O(n^{−δ/8}), O(n^{−δ/16}); all sufficiently large n → one constant C and one N chosen after δ, before n and d; reason: standard reading of O(·) for a fixed δ
--   - encoding: lim_{n→∞} P = 1 → ∀ θ > 0, ∃ N, ∀ n ≥ N: P ≥ 1 − θ; reason: probabilities are at most 1
--   - encoding: G ∼ G(n,d) for every n → n restricted to Even (n*d); reason: G(n,d) is defined only for nd even (Definition 4.2, p. 16); the published type is empty otherwise
--   - encoding: configuration-model multigraph G → its simple graph AFIsingKS.toGraph M; reason: self-loops and multi-edges do not affect matchings (p. 16)
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Theorem 4.3, p. 16

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport

namespace RandRegSparse

/-- **Theorem 4.3** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Theorem 4.3, p. 16). Suppose `D ∼ D_p`, `q = 1 − p`.
(a) There are `ε₀, c > 0` such that for every `0 < ε < ε₀` and every integer
`d ≥ (log(1/ε) + cε log²(1/ε))/log(1/q)`, a random `G ∼ G(n, d)` satisfies
`lim_{n→∞} P_G{L(G) ≤ εn} = 1`.
(b) For every `δ > 0` and all sufficiently large `n`, if `d ≥ (1 + δ) log n/log(1/q)` then
`E_G[L(G)] = O(n^{−δ/8})`, and consequently `P_G{L(G) ≤ n^{−δ/16}} ≥ 1 − O(n^{−δ/16})`.

**Formalization Note.** `G(n, d)` is `AFIsingKS.Matching n d` under `cmProb`/`cmE`; it exists only
for `nd` even, so the limit in (a) and every `n` in (b) range over `n` with `nd` even (`Even (n*d)`).
`L(G)` is `SparseMatchingDesign.matchingLoss p ⊤ (toGraph M)` (loops and multi-edges removed,
p. 16). Since probabilities are at most `1`, `lim P = 1` is `∀ θ > 0, ∃ N, ∀ n ≥ N, P ≥ 1 − θ`.
`O(·)` is one constant `C` (depending on `p, δ`) chosen with `N` before `n` and `d`; there is no upper
bound on `d`. -/
theorem theorem_4_3 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ d : ℕ,
      (Real.log (1 / ε) + c * ε * Real.log (1 / ε) ^ 2) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
      ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * d) →
        1 - θ ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ ε * n)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
      (1 + δ) * Real.log n / Real.log (1 / (1 - p)) ≤ (d : ℝ) → Even (n * d) →
        AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d =>
            SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M)) ≤
          C * (n : ℝ) ^ (-δ / 8) ∧
        1 - C * (n : ℝ) ^ (-δ / 16) ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ (n : ℝ) ^ (-δ / 16))) := by sorry

end RandRegSparse
