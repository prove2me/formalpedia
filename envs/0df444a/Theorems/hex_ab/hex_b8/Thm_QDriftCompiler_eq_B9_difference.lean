-- Prove2me | Theorems.hex_ab.hex_b8.Thm_QDriftCompiler_eq_B9_difference
-- name    : QDriftCompiler.eq_B9_difference
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:51.104937+00:00
-- url     : https://prove2.me/theorems/abb82149-3273-5453-a400-89a22bd8e227
-- title:
--   Display after Eq. (B9) — $\mathcal U_N-\mathcal E$ as second-order tails, and its diamond-norm bound
-- statement:
--   Setting: $\mathbb C^d$ with $d\times d$ complex matrices as operators; $H=\sum_{j=1}^L h_jH_j$ with $L\ge1$, every $H_j$ Hermitian with $\|H_j\|\le1$ (operator norm), every $h_j>0$, $\lambda=\sum_jh_j$. The qDRIFT channel is $\mathcal E(\rho)=\sum_j\frac{h_j}{\lambda}e^{i\tau H_j}\rho e^{-i\tau H_j}$ with $\tau=\lambda t/N$, $\mathcal U_N(\rho)=e^{itH/N}\rho e^{-itH/N}$, $\mathcal U(\rho)=e^{itH}\rho e^{-itH}$, $\|\mathcal P\|_\diamond=\sup_{\|X\|_1=1}\|(\mathcal P\otimes\mathrm{id}_d)(X)\|_1$ over all operators $X$ on $\mathbb C^d\otimes\mathbb C^d$, and $d_\diamond(\mathcal A,\mathcal B)=\tfrac12\|\mathcal A-\mathcal B\|_\diamond$. For every $t\ge0$ and $N\ge1$, with $\tau=\lambda t/N$: for every operator $\rho$ the series converge and
--
--   $$(\mathcal U_N-\mathcal E)(\rho)=\sum_{n=2}^\infty\frac{t^n\mathcal L^n(\rho)}{n!N^n}-\sum_j\frac{h_j}{\lambda}\sum_{n=2}^\infty\frac{\lambda^nt^n\mathcal L_j^n(\rho)}{n!N^n},$$
--
--   and $\|\mathcal U_N-\mathcal E\|_\diamond\le\sum_{n\ge2}\frac{t^n\|\mathcal L^n\|_\diamond}{n!N^n}+\sum_j\frac{h_j}{\lambda}\sum_{n\ge2}\frac{\lambda^nt^n\|\mathcal L_j^n\|_\diamond}{n!N^n}$.
--
--   Differences from the source:
--   - generalization: every H_j normalised, ‖H_j‖ = 1 (p. 2) → opNorm (Hs j) ≤ 1; reason: the argument uses only ‖H_j‖ ≤ 1; normalised terms satisfy it, so the statement specializes to the source
--   - generalization: t > 0 (App. B: 'all variables are positive real numbers') → 0 ≤ t; reason: at t = 0 both channels are the identity and every bound is trivially true; positive t is a special case
--   - encoding: terms j = 1, …, L → j : Fin L (0-based); reason: relabelling of the index set; same instances
--   - encoding: identities between series of superoperators → the same identities applied to every operator ρ, with Summable/HasSum and tsum in the matrix space; reason: two linear maps are equal iff they agree on every ρ; Summable/HasSum assert the convergence the source takes for granted, so no tsum junk value is used
--   - encoding: real-valued ‖·‖⋄ and d⋄ → diamondNorm, diamondDist in ℝ≥0∞ (the true supremum), real quantities embedded by ENNReal.ofReal; reason: the supremum is finite for every linear map on a finite-dimensional space, so the values are the source's; ℝ≥0∞ avoids the junk value of a real sSup
--   - generalization: system ℂ^d with d ≥ 1 (pp. 2, 5) → any d : ℕ (d = 0 allowed); reason: at d = 0 every operator space is zero and the statement holds trivially; every d ≥ 1 is a source instance, so it specializes to the source
-- source:
--   arXiv:1811.08017v2, Display after Eq. (B9) (p. 6)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, display after Eq. (B9) (p. 6): with `τ = λt/N`, for every operator `ρ`
the series converge and
`(U_N − E)(ρ) = Σ_{n≥2} tⁿLⁿ(ρ)/(n!Nⁿ) − Σ_j (h_j/λ) Σ_{n≥2} λⁿtⁿL_jⁿ(ρ)/(n!Nⁿ)`, and
`‖U_N − E‖⋄ ≤ Σ_{n≥2} tⁿ‖Lⁿ‖⋄/(n!Nⁿ) + Σ_j (h_j/λ) Σ_{n≥2} λⁿtⁿ‖L_jⁿ‖⋄/(n!Nⁿ)`.
Here `U_N(ρ) = e^{itH/N} ρ e^{−itH/N}` and `E` is the qDRIFT channel at `τ = λt/N`. -/
theorem eq_B9_difference {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : 1 ≤ N) :
    (∀ ρ : Op d,
      Summable (fun n : ℕ => (((t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) : ℝ) : ℂ) •
        ((liouvillian (hamiltonian h Hs) ^ (n + 2)) ρ)) ∧
      (∀ j, Summable (fun n : ℕ =>
        (((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) : ℝ) : ℂ) •
          ((liouvillian (Hs j) ^ (n + 2)) ρ))) ∧
      (expConj (hamiltonian h Hs) (t / N) - qdriftChannel h Hs (lam h * t / N)) ρ =
        (∑' n : ℕ, (((t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) : ℝ) : ℂ) •
          ((liouvillian (hamiltonian h Hs) ^ (n + 2)) ρ)) -
        ∑ j, (((h j / lam h : ℝ)) : ℂ) • ∑' n : ℕ,
          (((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) : ℝ) : ℂ) •
            ((liouvillian (Hs j) ^ (n + 2)) ρ)) ∧
    diamondNorm (expConj (hamiltonian h Hs) (t / N) - qdriftChannel h Hs (lam h * t / N)) ≤
      (∑' n : ℕ, ENNReal.ofReal (t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) *
          diamondNorm (liouvillian (hamiltonian h Hs) ^ (n + 2))) +
        ∑ j, ENNReal.ofReal (h j / lam h) * ∑' n : ℕ,
          ENNReal.ofReal (lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) *
            diamondNorm (liouvillian (Hs j) ^ (n + 2)) := by sorry

end QDriftCompiler
