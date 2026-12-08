-- Prove2me | Theorems.hex_a3.hex_5d.Thm_QDriftCompiler_eq_B13_first
-- name    : QDriftCompiler.eq_B13_first
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:52.554708+00:00
-- url     : https://prove2.me/theorems/a35d01d1-1894-5690-aca0-4790d64b6a29
-- title:
--   Eq. (B13), first inequality — $d_\diamond(\mathcal U,\mathcal E^N)\le N\,d_\diamond(\mathcal U_N,\mathcal E)$
-- statement:
--   Setting: $\mathbb C^d$ with $d\times d$ complex matrices as operators; $H=\sum_{j=1}^L h_jH_j$ with $L\ge1$, every $H_j$ Hermitian with $\|H_j\|\le1$ (operator norm), every $h_j>0$, $\lambda=\sum_jh_j$. The qDRIFT channel is $\mathcal E(\rho)=\sum_j\frac{h_j}{\lambda}e^{i\tau H_j}\rho e^{-i\tau H_j}$ with $\tau=\lambda t/N$, $\mathcal U_N(\rho)=e^{itH/N}\rho e^{-itH/N}$, $\mathcal U(\rho)=e^{itH}\rho e^{-itH}$, $\|\mathcal P\|_\diamond=\sup_{\|X\|_1=1}\|(\mathcal P\otimes\mathrm{id}_d)(X)\|_1$ over all operators $X$ on $\mathbb C^d\otimes\mathbb C^d$, and $d_\diamond(\mathcal A,\mathcal B)=\tfrac12\|\mathcal A-\mathcal B\|_\diamond$. For every $t\ge0$ and $N\ge1$, with $\mathcal E^N$ the $N$-fold composition: $d_\diamond(\mathcal U,\mathcal E^N)\le N\,d_\diamond(\mathcal U_N,\mathcal E)$.
--
--   Differences from the source:
--   - generalization: every H_j normalised, ‖H_j‖ = 1 (p. 2) → opNorm (Hs j) ≤ 1; reason: the argument uses only ‖H_j‖ ≤ 1; normalised terms satisfy it, so the statement specializes to the source
--   - generalization: t > 0 (App. B: 'all variables are positive real numbers') → 0 ≤ t; reason: at t = 0 both channels are the identity and every bound is trivially true; positive t is a special case
--   - reading: d(U_N, E) in (B10)-(B13), a symbol not defined separately → diamondDist (d⋄ with the factor ½); reason: the sentence before (B10) says 'Since our definition of diamond distance includes a factor 1/2, we have d(U_N, E) ≤ …', and (B13) writes d⋄(U, E^N) ≤ N d(U_N, E)
--   - encoding: terms j = 1, …, L → j : Fin L (0-based); reason: relabelling of the index set; same instances
--   - encoding: real-valued ‖·‖⋄ and d⋄ → diamondNorm, diamondDist in ℝ≥0∞ (the true supremum), real quantities embedded by ENNReal.ofReal; reason: the supremum is finite for every linear map on a finite-dimensional space, so the values are the source's; ℝ≥0∞ avoids the junk value of a real sSup
--   - generalization: system ℂ^d with d ≥ 1 (pp. 2, 5) → any d : ℕ (d = 0 allowed); reason: at d = 0 every operator space is zero and the statement holds trivially; every d ≥ 1 is a source instance, so it specializes to the source
-- source:
--   arXiv:1811.08017v2, Eq. (B13), first inequality (p. 7)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Eq. (B13), first inequality (p. 7): `d⋄(U, E^N) ≤ N d⋄(U_N, E)`, where
`U(ρ) = e^{itH} ρ e^{−itH}`, `U_N(ρ) = e^{itH/N} ρ e^{−itH/N}`, `E` is the qDRIFT channel at
`τ = λt/N` and `E^N` its `N`-fold composition. -/
theorem eq_B13_first {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : 1 ≤ N) :
    diamondDist (expConj (hamiltonian h Hs) t) (qdriftChannel h Hs (lam h * t / N) ^ N) ≤
      (N : ℝ≥0∞) *
        diamondDist (expConj (hamiltonian h Hs) (t / N)) (qdriftChannel h Hs (lam h * t / N)) := by sorry

end QDriftCompiler
