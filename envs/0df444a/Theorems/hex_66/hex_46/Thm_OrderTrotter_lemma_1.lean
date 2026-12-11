-- Prove2me | Theorems.hex_66.hex_46.Thm_OrderTrotter_lemma_1
-- name    : OrderTrotter.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:56.19776+00:00
-- url     : https://prove2.me/theorems/6646251b-cb16-553f-a497-f3a486bae776
-- title:
--   Lemma 1: $c(\sigma_{\pi,k,l})=(c(\pi)_k,\dots,c(\pi)_{k+l-1})$
-- statement:
--   For $\pi\in S_n$ and integers $1\le k\le k+l\le n$, let $\sigma_{\pi,k,l}\in S_{l+1}$ be the relative order of $k,k+1,\dots,k+l$ within $\pi$ (Definition 2; label $k+a$ relabelled $a+1$): $k+a$ appears before $k+b$ in $\pi(1,\dots,n)$ iff $a+1$ appears before $b+1$ in $\sigma_{\pi,k,l}$. Then the consecutive-label ordering pattern of $\sigma_{\pi,k,l}$ is the substring of $c(\pi)$ from $k$ to $k+l-1$:
--   $$c(\sigma_{\pi,k,l})=(c(\pi)_k,c(\pi)_{k+1},\dots,c(\pi)_{k+l-1}).$$
--
--   Differences from the source:
--   - encoding: σ_{π,k,l} specified by the relative-order property of Definition 2 → relOrder π k l := Tuple.sort of the positions of k, …, k+l; the item also asserts that it has the property of Definition 2; reason: the property determines σ uniquely; asserting it shows the construction is the paper's σ
--   - encoding: c(π) ∈ {0,1}^{n−1}, S_n → pattern π : ℕ → Bool (1-based, false outside 1..n−1), Equiv.Perm (Fin n) read as position ↦ label; reason: same objects
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Lemma 1, p. 4

import Mathlib
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern

set_option autoImplicit false

namespace OrderTrotter

/-- Lemma 1 (arXiv:2610.03672v1, p. 4, Eq. (4)). For `π ∈ S_n` and `1 ≤ k ≤ k + l ≤ n`, the
relative order `σ = σ_{π,k,l}` of `k, …, k + l` within `π` (Definition 2) satisfies: `k + a`
appears before `k + b` in `π` iff `a + 1` appears before `b + 1` in `σ`; and the ordering pattern
of `σ` is the substring of `c(π)` from `k` to `k + l − 1`:
`c(σ_{π,k,l})_i = c(π)_{k+i−1}` for `1 ≤ i ≤ l`. -/
theorem lemma_1 (n : ℕ) (π : Equiv.Perm (Fin n)) (k l : ℕ) (hk : 1 ≤ k) (hkl : k + l ≤ n) :
    (∀ a b : Fin (l + 1),
      (relOrder π k l).symm a < (relOrder π k l).symm b ↔ pos π (k + a) < pos π (k + b)) ∧
    ∀ i, 1 ≤ i → i ≤ l → pattern (relOrder π k l) i = pattern π (k + i - 1) := by sorry

end OrderTrotter
