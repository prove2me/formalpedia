-- Prove2me | Theorems.hex_97.hex_16.Thm_AgainstProb_lemma_B_6
-- name    : AgainstProb.lemma_B_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:23.919417+00:00
-- url     : https://prove2.me/theorems/9716a8a8-50fd-562a-92a6-280c76d2823b
-- title:
--   Lemma B.6 — the ordered spectra of σ(n) and of every maximally mixed ρ(m) are at least 2/11 apart in ℓ¹ for large n
-- statement:
--   Let $\{|n\rangle\}_{n\in\mathbb N}$ be an orthonormal basis of an infinite-dimensional $H$, $\rho^{(m)}=\frac1m\sum_{k=0}^{m-1}|k\rangle\langle k|$ and $\sigma^{(n)}=\sum_{k=0}^{n-1}\frac{2(n-k)}{n(n+1)}|k\rangle\langle k|$ (B.23). The decreasingly ordered spectra are $r_m(k)=\frac1m$ for $k<m$ and $s_n(k)=\frac{2(n-k)}{n(n+1)}$ for $k<n$, both $0$ beyond. There is $N\in\mathbb N$ such that for all $m\ge1$ and $n\ge N$,
--   $$\|\operatorname{spec}(\sigma^{(n)})-\operatorname{spec}(\rho^{(m)})\|_1=\sum_{k}|s_n(k)-r_m(k)|\ge\tfrac2{11}.$$
--
--   Differences from the source:
--   - reading: for all m ∈ ℕ → for all m ≥ 1; reason: ρ(0) = (1/0)·0 is not a state; ρ(m) is a state exactly for m ≥ 1 (excluded case m = 0)
--   - encoding: ‖spec(σ(n)) − spec(ρ(m))‖₁ for the states (B.23) on H → Σ_{k < max(n,m)} |s_n(k) − r_m(k)| for the explicit decreasing eigenvalue sequences; reason: σ(n), ρ(m) are diagonal in the basis with decreasing diagonals; the terms vanish for k ≥ max(n,m)
-- source:
--   arXiv:2601.18872v2, Lemma B.6, p. 24

import Mathlib

open Finset

namespace AgainstProb

/-- Lemma B.6 (arXiv:2601.18872v2, p. 24): for the diagonal states
`ρ(m) = (1/m) Σ_{k<m} |k⟩⟨k|` and `σ(n) = Σ_{k<n} 2(n − k)/(n(n + 1)) |k⟩⟨k|` (B.23), whose
decreasingly ordered spectra are `r_m(k) = 1/m` (`k < m`) and `s_n(k) = 2(n − k)/(n(n + 1))`
(`k < n`), padded by zeros, there is an `N` such that
`‖spec(σ(n)) − spec(ρ(m))‖₁ = Σ_k |s_n(k) − r_m(k)| ≥ 2/11` for all `m ≥ 1` and `n ≥ N`. -/
theorem lemma_B_6 :
    ∃ N : ℕ, ∀ m n : ℕ, 1 ≤ m → N ≤ n →
      (2 / 11 : ℝ) ≤ ∑ k ∈ Finset.range (max n m),
        |(if k < n then 2 * ((n : ℝ) - k) / ((n : ℝ) * (n + 1)) else 0) -
          (if k < m then 1 / (m : ℝ) else 0)| := by sorry

end AgainstProb
