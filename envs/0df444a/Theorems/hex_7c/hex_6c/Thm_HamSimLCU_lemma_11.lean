-- Prove2me | Theorems.hex_7c.hex_6c.Thm_HamSimLCU_lemma_11
-- name    : HamSimLCU.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:01.628499+00:00
-- url     : https://prove2.me/theorems/7c6c5dcf-acc2-5987-9afa-ada08b506841
-- title:
--   Lemma 11 (corrected: coefficients solving (19)) — without addition errors, $r$ steps of $M_{k,k}(t/r)$ within $5r$ attempts, error $\le\epsilon$ w.p. $\ge1-e^{-r/13}$
-- statement:
--   Let $k\ge1$ and let $H=\sum_{j=1}^mH_j$ with $H_j$ Hermitian and $\|H_j\|\le h$. Let $\gamma$ satisfy Definition 1 and $\gamma\ge1+\log(\eta)/2+\frac1{2k}\log\big((2k)^{5/2}/(1/2)\big)$ (Corollary 7 with $\delta=1/2$). Let $M_{k,k}$ use Suzuki's $S_k$, the nodes (16) and the coefficients $C^{(k)}_q$ solving (19), with $|C^{(k)}_q|\le2$. Let $t\ge0$, $0<\epsilon\le mhtk^{-4k}$, and let the integer $r$ satisfy
--   $$r\ge(2m(5/3)^{k-1}ht)^{1+1/(4k)}/(\epsilon/5)^{1/(4k)}.$$
--   Then on every unit input, assuming that no addition errors occur, the Section IV procedure with $\lambda=t/r$ completes $r$ successful steps within $5r$ subtraction attempts and approximate inversions, with error at most $\epsilon$ from $U(t)$ in the sense of Eq. (66), with probability at least $1-e^{-r/13}$.
--
--   Differences from the source:
--   - correction: the coefficients C_q of (17) → coeffCorr k ℓ, the solution of the order conditions (19) for χ = k (equal to (17) when k = 1); reason: (17) solves (19) only for χ = 1, so Lemma 4 and hence Lemma 8 fail for k ≥ 2 with (17): Lemma 11 rests on Lemma 8 (proof, p. 12), whose counterexample shows a per-step error of order λ^{2k+3} for k ≥ 2, so r·c(t/r)^{2k+3} exceeds ϵ as ϵ → 0 with r ∝ ϵ^{−1/(4k)}; excluded cases: none for k = 1, every k ≥ 2 with (17)
--   - encoding: γ with e^{γ(k+1)} an integer (Definition 1); the ℓ_q distinct natural numbers (p. 4) → Def1Param k γ L: e^{γ(k+1)} = L ∈ ℕ and k < L; reason: L ∈ {1,…,k} makes (17) and (19) divide by zero; only undefined cases are excluded
--   - reading: the symmetric product formula S_χ of Definition 1 → Suzuki's S_k of Eq. (11) (published SparseHamSim.suzuki, 2m·5^{k−1} exponentials); reason: Section IV uses Suzuki's formulas with χ = k (Eqs. (47), (49))
--   - reading: 'a quantum computer can approximately implement U(t) as M_{k,k}(t/r)^r … assuming that no addition errors occur … no more than 5r subtraction attempts and approximate inversions' → the Section IV procedure with Born-rule probabilities on Theorem 3's circuits renormalized on the event that every addition succeeds (exact inversions); a complete run has r successes within 5r attempts and inversions; reason: the procedure described on pp. 11-12 and in the proof of Lemma 11
--   - reading: a failed subtraction applies E_k(λ) of (53) → the state after a failed attempt is E(λ)φ with weights |C_q|; reason: the paper says so (p. 11); Theorem 3's circuit gives a multiple of (A+B)φ instead, equal only if Σ₊ = Σ₋ (recorded for the moderator)
--   - reading: error at most ϵ → the run's operation (M(λ) per success, E(−λ)∘E(λ) per failure with inversion) is within ϵ of U(t) on every unit vector; reason: Eq. (66) bounds the operator-norm error of this operation; E is normalized, so the operator norm is taken as the maximum over unit vectors
--   - reading: γ chosen as in Corollary 7 with δ = 1/2 → γ ≥ 1 + log(η)/2 + log((2k)^{5/2}/(1/2))/(2k), together with Definition 1; reason: Corollary 7's hypothesis at δ = 1/2
--   - encoding: ϵ ≤ mhtk^{−4k}; t the evolution time → 0 < ϵ ≤ mhtk^{−4k}, t ≥ 0; reason: (ϵ/5)^{1/4k} is a denominator; evolution times are nonnegative
--   - generalization: H_j in ℂ^(2^n×2^n) → matrices over any finite index type ι; reason: the n-qubit case is ι = Fin (2^n)
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Lemma 11, p. 12

import Mathlib
import Definitions.hex_25.hex_d7.Def_HamSimLCU_SectionIV

/-!
# Lemma 11 (arXiv:1202.5822v1, p. 12), corrected

Let `M_{k,k}` be the multi-product formula with Suzuki's `S_k`, the nodes `ℓ_q` of Definition 1
and the coefficients `C_q` solving the order conditions (19) for `χ = k`, with `|C_q| ≤ 2`. Let `γ`
be chosen as in Corollary 7 with `δ = 1/2`, `0 < ϵ ≤ mhtk^{−4k}` and let the integer `r` satisfy
`r ≥ (2m(5/3)^{k−1}ht)^{1+1/(4k)}/(ϵ/5)^{1/(4k)}`. Then on every unit input, assuming that no
addition errors occur, the Section IV procedure with `λ = t/r` completes `r` successful steps
within `5r` subtraction attempts and approximate inversions, with operation within `ϵ` of `U(t)`
in the sense of Eq. (66), with probability at least `1 − e^{−r/13}`.

The printed lemma uses the coefficients (17); it rests on Lemma 8, which is false for them when
`k ≥ 2`.
-/

namespace HamSimLCU

theorem lemma_11 {ι : Type*} [Fintype ι] [DecidableEq ι] (m k : ℕ) (hk : 1 ≤ k)
    (H : Fin m → Matrix ι ι ℂ) (h : ℝ) (hH : IsHamFamily H h) (γ : ℝ) (L : ℕ)
    (hL : Def1Param k γ L)
    (hγ : 1 + Real.log eta / 2 + Real.log ((2 * (k : ℝ)) ^ ((5 : ℝ) / 2) / (1 / 2)) / (2 * k) ≤ γ)
    (hC : ∀ q, |coeffCorr k (nodes k L) q| ≤ 2) (t ϵ : ℝ) (ht : 0 ≤ t) (hϵ : 0 < ϵ)
    (hϵt : ϵ ≤ m * h * t * (k : ℝ) ^ (-(4 * (k : ℝ)))) (r : ℕ)
    (hr : (2 * m * (5 / 3 : ℝ) ^ (k - 1) * h * t) ^ (1 + 1 / (4 * (k : ℝ))) /
        (ϵ / 5) ^ (1 / (4 * (k : ℝ))) ≤ r)
    (ψ : ι → ℂ) (hψ : SparseHamSim.IsUnitVec ψ) :
    1 - Real.exp (-(r : ℝ) / 13) ≤
      secIVGoodProb true (coeffCorr k (nodes k L)) (mpfUnitaries H k (nodes k L)) (t / r) r
        (evolU H t) ϵ ψ := by sorry

end HamSimLCU
