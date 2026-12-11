-- Prove2me | Theorems.hex_bc.hex_29.Thm_DaviesMFHeis_lemma_D_6_corrected
-- name    : DaviesMFHeis.lemma_D_6_corrected
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T00:20:55.641379+00:00
-- url     : https://prove2.me/theorems/bc291374-787c-59ac-adf2-d4f7872f7c68
-- title:
--   Lemma D.6 — integral bound for separated samples with an endpoint allowance
-- statement:
--   For a nonnegative continuously differentiable function $h$ on $[0,1]$, suppose a partition divides the interval into $d+1$ pieces on each of which $h$ is monotone. Let the increasing sample points have pairwise separation at least $\Delta>0$. For any two sample indices $j\leq\ell$,
--   $$\sum_{i=j}^{\ell}h(x_i)\leq\frac{1}{\Delta}\int_{x_j}^{x_\ell} h(y)\,dy+(d+1)\max_{[x_j,x_\ell]}h.$$
--   The endpoint allowance applies even when the interval contains just one sample. This corrects the integral scope in the [original platform transcription](https://prove2.me/theorems/28fdb704-3874-5d35-b7ab-55269dfd3172).
-- source:
--   Basso et al., Appendix D, Lemma D.6, Eq. (D.25), https://arxiv.org/html/2607.21798v1#A4.Thmtheorem6

import Definitions.hex_ab.hex_8c.Def_DaviesMFHeis_Laplace

open Set

namespace DaviesMFHeis

/-- **Lemma D.6** (p. 40). Let `h : [0,1] → ℝ` be non-negative and continuously differentiable, with
`[0,1]` split into `d + 1` consecutive intervals on each of which `h` is monotone (`h'` changes sign at
most `d` times), and let `x_1 < ⋯ < x_N` in `[0,1]` have pairwise distances at least `Δ > 0` (`Δ` the
minimum distance). Then for `j ≤ ℓ`,
`∑_{i=j}^{ℓ} h(x_i) ≤ Δ^{−1} ∫_{x_j}^{x_ℓ} h(y) dy + (d+1) max_{x ∈ [x_j, x_ℓ]} h(x)`. -/
theorem lemma_D_6_corrected (h : ℝ → ℝ) (h0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hC : ContDiffOn ℝ 1 h (Icc 0 1)) (d : ℕ) (t : Fin (d + 2) → ℝ) (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (d + 1)) = 1) (htm : Monotone t)
    (hmono : ∀ k : Fin (d + 1), MonotoneOn h (Icc (t k.castSucc) (t k.succ)) ∨
      AntitoneOn h (Icc (t k.castSucc) (t k.succ)))
    (N : ℕ) (x : Fin N → ℝ) (hx : StrictMono x) (hx01 : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (Δ : ℝ) (hΔ : 0 < Δ) (hΔx : ∀ i j, i ≠ j → Δ ≤ |x i - x j|) (j l : Fin N) (hjl : j ≤ l) :
    ∑ i ∈ Finset.Icc j l, h (x i) ≤
      Δ⁻¹ * (∫ y in x j..x l, h y) + (d + 1) * sSup (h '' Icc (x j) (x l)) := by sorry

end DaviesMFHeis
