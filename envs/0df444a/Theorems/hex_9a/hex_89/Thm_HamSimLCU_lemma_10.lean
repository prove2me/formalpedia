-- Prove2me | Theorems.hex_9a.hex_89.Thm_HamSimLCU_lemma_10
-- name    : HamSimLCU.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:00.57015+00:00
-- url     : https://prove2.me/theorems/9a897230-9eca-5138-b4ce-275dd5e3b14a
-- title:
--   Lemma 10 (corrected: $|\lambda|$ in the hypothesis) — the inversion error $\max_\psi\|(1-E_k(-\lambda)E_k(\lambda))\psi\|\le(2mk(5/3)^{k-1}h\lambda)^{4k+2}$
-- statement:
--   Let $k\ge1$ and let $H=\sum_{j=1}^mH_j$ with $H_j$ Hermitian and $\|H_j\|\le h$. Let $\gamma$ satisfy Definition 1. Let $E(\lambda)\psi=N(\lambda)\psi/\|N(\lambda)\psi\|$ with $N(\lambda)=\sum_qw_qS_k(\lambda/\ell_q)^{\ell_q}$, Suzuki's $S_k$, the nodes (16) and weights $w_q\ge0$ with $\sum_qw_q>0$ (Eq. (53) has $w_q=|C_q|$). If $2mk(5/3)^{k-1}h|\lambda|\le1/2$, then for every unit $\psi$
--   $$\|\psi-E(-\lambda)E(\lambda)\psi\|\le(2mk(5/3)^{k-1}h\lambda)^{4k+2}.$$
--
--   Differences from the source:
--   - generalization: the weights |C_q| with C_q from Definition 1 → any weights w_q ≥ 0 with ∑_q w_q > 0; reason: the proof (56)-(63) uses only positivity of the weights (‖C‖₁ cancels); the |C_q| of (17), all nonzero, are a special case; the corrected Section IV procedure uses the |C_q| of (19)
--   - correction: hypothesis 2mk(5/3)^{k−1}hλ ≤ 1/2 → 2mk(5/3)^{k−1}h|λ| ≤ 1/2; reason: for λ < 0 the printed hypothesis holds for every λ, so it would assert the bound for arbitrarily large |λ|, which its proof (the smallness conditions in (59), (61)) does not cover; λ = t/r ≥ 0 in the paper, where both agree; excluded cases: λ < 0 with 2mk(5/3)^{k−1}h|λ| > 1/2
--   - reading: the symmetric product formula S_χ of Definition 1 → Suzuki's S_k of Eq. (11) (published SparseHamSim.suzuki, 2m·5^{k−1} exponentials); reason: Section IV uses Suzuki's formulas with χ = k (Eqs. (47), (49))
--   - reading: max_{|ψ⟩} ‖(1 − E_k(−λ)E_k(λ))|ψ⟩‖ ≤ … → the bound for every unit vector ψ; reason: a maximum bounded by b is a bound at every unit vector
--   - generalization: H_j in ℂ^(2^n×2^n) → matrices over any finite index type ι; reason: the n-qubit case is ι = Fin (2^n)
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Lemma 10, p. 11

import Mathlib
import Definitions.hex_25.hex_d7.Def_HamSimLCU_SectionIV

/-!
# Lemma 10 (arXiv:1202.5822v1, p. 11)

Let `E(λ)ψ = N(λ)ψ/‖N(λ)ψ‖` with `N(λ) = ∑_q w_q S_k(λ/ℓ_q)^{ℓ_q}` (Eq. (53)), Suzuki's `S_k`, the
nodes `ℓ_q` of Definition 1 and nonnegative weights `w_q`, not all zero (the paper's
`w_q = |C_q|`). If `2mk(5/3)^{k−1}h|λ| ≤ 1/2`, then for every unit `ψ`,
`‖(1 − E(−λ)E(λ))ψ‖ ≤ (2mk(5/3)^{k−1}hλ)^{4k+2}`.
-/

namespace HamSimLCU

theorem lemma_10 {ι : Type*} [Fintype ι] [DecidableEq ι] (m k : ℕ) (hk : 1 ≤ k)
    (H : Fin m → Matrix ι ι ℂ) (h : ℝ) (hH : IsHamFamily H h) (γ : ℝ) (L : ℕ)
    (hL : Def1Param k γ L) (w : Fin (k + 1) → ℝ) (hw : ∀ q, 0 ≤ w q) (hw1 : 0 < ∑ q, w q)
    (lam : ℝ) (hsmall : 2 * m * k * (5 / 3 : ℝ) ^ (k - 1) * h * |lam| ≤ 1 / 2)
    (ψ : ι → ℂ) (hψ : SparseHamSim.IsUnitVec ψ) :
    vnorm (ψ - Ek w (mpfUnitaries H k (nodes k L)) (-lam)
        (Ek w (mpfUnitaries H k (nodes k L)) lam ψ)) ≤
      (2 * m * k * (5 / 3 : ℝ) ^ (k - 1) * h * lam) ^ (4 * k + 2) := by sorry

end HamSimLCU
