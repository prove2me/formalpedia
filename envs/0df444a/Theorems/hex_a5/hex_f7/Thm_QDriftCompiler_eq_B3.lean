-- Prove2me | Theorems.hex_a5.hex_f7.Thm_QDriftCompiler_eq_B3
-- name    : QDriftCompiler.eq_B3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:48.668644+00:00
-- url     : https://prove2.me/theorems/a5f74cef-353c-5e60-b9b4-c626cb571066
-- title:
--   Eq. (B3) — $\|\mathcal L\|_\diamond\le2\|H\|\le2\lambda$
-- statement:
--   Setting: $\mathbb C^d$ with $d\times d$ complex matrices as operators; $H=\sum_{j=1}^L h_jH_j$ with $L\ge1$, every $H_j$ Hermitian with $\|H_j\|\le1$ (operator norm), every $h_j>0$, $\lambda=\sum_jh_j$. The qDRIFT channel is $\mathcal E(\rho)=\sum_j\frac{h_j}{\lambda}e^{i\tau H_j}\rho e^{-i\tau H_j}$ with $\tau=\lambda t/N$, $\mathcal U_N(\rho)=e^{itH/N}\rho e^{-itH/N}$, $\mathcal U(\rho)=e^{itH}\rho e^{-itH}$, $\|\mathcal P\|_\diamond=\sup_{\|X\|_1=1}\|(\mathcal P\otimes\mathrm{id}_d)(X)\|_1$ over all operators $X$ on $\mathbb C^d\otimes\mathbb C^d$, and $d_\diamond(\mathcal A,\mathcal B)=\tfrac12\|\mathcal A-\mathcal B\|_\diamond$. For $\mathcal L(\rho)=i(H\rho-\rho H)$: $\|\mathcal L\|_\diamond\le2\|H\|$ and $2\|H\|\le2\lambda$.
--
--   Differences from the source:
--   - generalization: every H_j normalised, ‖H_j‖ = 1 (p. 2) → opNorm (Hs j) ≤ 1; reason: the argument uses only ‖H_j‖ ≤ 1; normalised terms satisfy it, so the statement specializes to the source
--   - encoding: terms j = 1, …, L → j : Fin L (0-based); reason: relabelling of the index set; same instances
--   - encoding: real-valued ‖·‖⋄ and d⋄ → diamondNorm, diamondDist in ℝ≥0∞ (the true supremum), real quantities embedded by ENNReal.ofReal; reason: the supremum is finite for every linear map on a finite-dimensional space, so the values are the source's; ℝ≥0∞ avoids the junk value of a real sSup
--   - generalization: system ℂ^d with d ≥ 1 (pp. 2, 5) → any d : ℕ (d = 0 allowed); reason: at d = 0 every operator space is zero and the statement holds trivially; every d ≥ 1 is a source instance, so it specializes to the source
-- source:
--   arXiv:1811.08017v2, Eq. (B3) (p. 6)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Eq. (B3) (p. 6): `‖L‖⋄ ≤ 2‖H‖ ≤ 2λ` for the Liouvillian
`L(ρ) = i(Hρ − ρH)` of `H = Σ_j h_j H_j`. Both inequalities. -/
theorem eq_B3 {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) :
    diamondNorm (liouvillian (hamiltonian h Hs)) ≤
        ENNReal.ofReal (2 * opNorm (hamiltonian h Hs)) ∧
      2 * opNorm (hamiltonian h Hs) ≤ 2 * lam h := by sorry

end QDriftCompiler
