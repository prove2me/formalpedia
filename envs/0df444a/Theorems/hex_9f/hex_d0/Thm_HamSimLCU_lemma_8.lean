-- Prove2me | Theorems.hex_9f.hex_d0.Thm_HamSimLCU_lemma_8
-- name    : HamSimLCU.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:42.313858+00:00
-- url     : https://prove2.me/theorems/9fd02947-3b6d-57f0-9c20-7ebc57955f23
-- title:
--   Lemma 8 (corrected: coefficients solving (19)) — $\|U(\lambda)-M_{k,k}(\lambda)\|\le(2m(5/3)^{k-1}h\lambda)^{4k+1}$
-- statement:
--   Let $k\ge1$ and let $H=\sum_{j=1}^mH_j$ with $H_j$ Hermitian and $\|H_j\|\le h$. Let $\gamma$ satisfy Definition 1 ($e^{\gamma(k+1)}=L\in\mathbb N$, $L>k$). Let $M_{k,k}(\lambda)=\sum_qC^{(k)}_qS_k(\lambda/\ell_q)^{\ell_q}$, built on Suzuki's $S_k$, the nodes (16) and the coefficients $C^{(k)}_q$ solving (19) with $\chi=k$. If $|C^{(k)}_q|\le2$ for all $q$, $\lambda\ge0$ and $h\lambda\le3\log2/(4mk(5/3)^{k-1})$, then
--   $$\|U(\lambda)-M_{k,k}(\lambda)\|\le(2m(5/3)^{k-1}h\lambda)^{4k+1}.$$
--
--   Differences from the source:
--   - correction: the coefficients C_q of (17) → coeffCorr k ℓ, the solution of the order conditions (19) for χ = k (equal to (17) when k = 1); reason: (17) solves (19) only for χ = 1, so Lemma 4 and hence Lemma 8 fail for k ≥ 2 with (17): H_1 = X, H_2 = Z, h = 1, k = 2, ℓ_3 = 20, C = (0.000835, −0.01347, 1.0127): at λ = 10^{−8} the error is 2.18·10^{−62} > (2m(5/3)h λ)^9 = 2.60·10^{−65} (order 7 instead of 9); excluded cases: none for k = 1, every k ≥ 2 with (17)
--   - encoding: γ with e^{γ(k+1)} an integer (Definition 1); the ℓ_q distinct natural numbers (p. 4) → Def1Param k γ L: e^{γ(k+1)} = L ∈ ℕ and k < L; reason: L ∈ {1,…,k} makes (17) and (19) divide by zero; only undefined cases are excluded
--   - reading: the symmetric product formula S_χ of Definition 1 → Suzuki's S_k of Eq. (11) (published SparseHamSim.suzuki, 2m·5^{k−1} exponentials); reason: Section IV uses Suzuki's formulas with χ = k (Eqs. (47), (49))
--   - generalization: H_j in ℂ^(2^n×2^n) → matrices over any finite index type ι; reason: the n-qubit case is ι = Fin (2^n)
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Lemma 8, p. 8

import Mathlib
import Definitions.hex_85.hex_45.Def_HamSimLCU_MultiProduct

/-!
# Lemma 8 (arXiv:1202.5822v1, p. 8), corrected

Let `M_{k,k}(λ) = ∑_q C_q S_k(λ/ℓ_q)^{ℓ_q}` with Suzuki's `S_k`, the nodes `ℓ_q` of Definition 1 and the
coefficients `C_q` solving the order conditions (19) for `χ = k`. If `|C_q| ≤ 2` for all `q`,
`λ ≥ 0` and `hλ ≤ 3 log 2/(4mk(5/3)^{k−1})`, then `‖U(λ) − M_{k,k}(λ)‖ ≤ (2m(5/3)^{k−1}hλ)^{4k+1}`.

The printed lemma uses the coefficients (17), for which it is false when `k ≥ 2` (`H = X + Z`,
`h = 1`, `k = 2`, `ℓ_3 = 20`, `λ = 10^{−8}`: error `2.18·10^{−62}` > bound `2.60·10^{−65}`). For `k = 1`
the two coefficient choices coincide.
-/

namespace HamSimLCU

theorem lemma_8 {ι : Type*} [Fintype ι] [DecidableEq ι] (m k : ℕ) (hk : 1 ≤ k)
    (H : Fin m → Matrix ι ι ℂ) (h : ℝ) (hH : IsHamFamily H h) (γ : ℝ) (L : ℕ)
    (hL : Def1Param k γ L) (hC : ∀ q, |coeffCorr k (nodes k L) q| ≤ 2) (lam : ℝ) (hlam : 0 ≤ lam)
    (hsmall : h * lam ≤ 3 * Real.log 2 / (4 * m * k * (5 / 3 : ℝ) ^ (k - 1))) :
    SparseHamSim.opNorm
        (evolU H lam - mpf (suzukiOp H k) (nodes k L) (coeffCorr k (nodes k L)) lam) ≤
      (2 * m * (5 / 3 : ℝ) ^ (k - 1) * h * lam) ^ (4 * k + 1) := by sorry

end HamSimLCU
