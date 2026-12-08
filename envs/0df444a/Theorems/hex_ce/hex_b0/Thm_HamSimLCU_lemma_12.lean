-- Prove2me | Theorems.hex_ce.hex_b0.Thm_HamSimLCU_lemma_12
-- name    : HamSimLCU.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:00.984931+00:00
-- url     : https://prove2.me/theorems/ceb01873-19bf-578c-beb1-86924125525b
-- title:
--   Lemma 12 (corrected: $e^{\gamma(k+1)}$ in item 1, coefficients solving (19)) — error $\le\epsilon$ w.p. $\ge1-\beta$ with $N_{\exp}\le1000m5^{k-1}k^{9/4}e^{(1+\log(\eta)/2)k}r$
-- statement:
--   Let $k\ge1$ and let $H=\sum_{j=1}^mH_j$ with $H_j$ Hermitian and $\|H_j\|\le h$. Let $t\ge0$, $\epsilon>0$ and $0<\beta\le1$. Put:
--
--   1. $L=\big\lceil\exp\big([1+\log(\eta)/2+\tfrac1{2k}\log(2(2k)^{5/2})](k+1)\big)\big\rceil$, i.e. $\gamma=\frac1{k+1}\log L$;
--   2. $\tilde\epsilon=\min(1,\epsilon,\beta,mhtk^{-4k})$;
--   3. $r=\big\lceil\max\{(4m(5/3)^{k-1}ht)^{1+1/(4k)}/(\tilde\epsilon/5)^{1/(4k)},\,13\log(2/\beta)\}\big\rceil$.
--
--   Run the Section IV procedure with $\lambda=t/r$, Suzuki's $S_k$, the nodes (16) and the coefficients solving (19) with $\chi=k$; addition errors count as failures. Then on every unit input it simulates $U(t)=e^{-iHt}$ with error at most $\epsilon$ (Eq. (66)) with probability at least $1-\beta$. On any run it uses at most $1000m5^{k-1}k^{9/4}e^{(1+\log(\eta)/2)k}r$ exponentials $e^{-iH_j\tau}$.
--
--   Differences from the source:
--   - correction: item 1: γ = (1/k) log⌈exp([1 + log(η)/2 + (1/2k) log(2(2k)^{5/2})]k)⌉ → γ = (1/(k+1)) log⌈exp([1 + log(η)/2 + (1/2k) log(2(2k)^{5/2})](k+1))⌉, i.e. e^{γ(k+1)} = L with L the ceiling; reason: the printed item makes e^{γk} an integer, but Definition 1 needs e^{γ(k+1)} ∈ ℕ and the proof (68) counts e^{γ(k+1)} Suzuki integrators; the repaired γ is the smallest admissible γ at the Corollary-7 threshold with δ = 1/2; excluded cases: none
--   - correction: the coefficients C_q of (17) → coeffCorr k ℓ, the solution of the order conditions (19) for χ = k (equal to (17) when k = 1); reason: (17) solves (19) only for χ = 1, so Lemma 4 and hence Lemma 8 fail for k ≥ 2 with (17): Lemma 12 rests on Lemma 11 and Lemma 8 (proof, p. 13), false for (17) when k ≥ 2; excluded cases: none for k = 1, every k ≥ 2 with (17)
--   - reading: the symmetric product formula S_χ of Definition 1 → Suzuki's S_k of Eq. (11) (published SparseHamSim.suzuki, 2m·5^{k−1} exponentials); reason: Section IV uses Suzuki's formulas with χ = k (Eqs. (47), (49))
--   - reading: 'a simulation of U(t) that has error at most ϵ with probability at least 1 − β' → the Section IV procedure with Born-rule probabilities on Theorem 3's circuits, addition errors as failures: the probability of a complete run (r successes within 5r attempts and inversions) with error at most ϵ is ≥ 1 − β on every unit input; reason: the implementation M̃_{k,k} 'described above' (pp. 11-13)
--   - reading: a failed subtraction applies E_k(λ) of (53) → the state after a failed attempt is E(λ)φ with weights |C_q|; reason: the paper says so (p. 11); Theorem 3's circuit gives a multiple of (A+B)φ instead, equal only if Σ₊ = Σ₋ (recorded for the moderator)
--   - reading: error at most ϵ → the run's operation (M(λ) per success, E(−λ)∘E(λ) per failure with inversion) is within ϵ of U(t) on every unit vector; reason: Eq. (66) bounds the operator-norm error of this operation; E is normalized, so the operator norm is taken as the maximum over unit vectors
--   - reading: N_exp, the number of exponentials of the form e^{−iH_jt} → secIVMaxExps = 5r ∑_q ℓ_q · |S_k(λ/ℓ_q)| (each attempt and inversion applies every W_q = S_k(λ/ℓ_q)^{ℓ_q} once; at most 5r of them), the maximum over runs; reason: the count of the proof (68), including controlled exponentials and inversions
--   - encoding: ϵ a desired error tolerance, β a failure bound, t the evolution time → ϵ > 0, 0 < β ≤ 1, t ≥ 0; reason: log(2/β) needs β > 0; a probability bound β > 1 is vacuous
--   - generalization: H_j in ℂ^(2^n×2^n) → matrices over any finite index type ι; reason: the n-qubit case is ι = Fin (2^n)
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Lemma 12, p. 13

import Mathlib
import Definitions.hex_25.hex_d7.Def_HamSimLCU_SectionIV

/-!
# Lemma 12 (arXiv:1202.5822v1, p. 13), corrected

For `k ≥ 1`, an error tolerance `ϵ > 0` and a failure bound `β ∈ (0, 1]`, put
1. `L = ⌈exp([1 + log(η)/2 + (1/(2k)) log(2(2k)^{5/2})](k+1))⌉` (so `γ = log(L)/(k+1)` and
   `e^{γ(k+1)} = L`),
2. `ϵ̃ = min(1, ϵ, β, mhtk^{−4k})`,
3. `r = ⌈max{(4m(5/3)^{k−1}ht)^{1+1/(4k)}/(ϵ̃/5)^{1/(4k)}, 13 log(2/β)}⌉`.
The Section IV procedure (addition errors included, as failures) with `λ = t/r`, Suzuki's `S_k`,
the nodes `ℓ_q` of Definition 1 and the coefficients solving (19) for `χ = k` simulates
`U(t) = e^{−iHt}` with error at most `ϵ` (Eq. (66)) with probability at least `1 − β` on every
unit input, and uses at most `1000 m 5^{k−1} k^{9/4} e^{(1+log(η)/2)k} r` exponentials `e^{−iH_jτ}`
on any run.

The printed item 1 makes `e^{γk}` an integer; Definition 1 needs `e^{γ(k+1)}` to be one. The printed
lemma uses the coefficients (17), for which Lemma 8 fails when `k ≥ 2`.
-/

namespace HamSimLCU

theorem lemma_12 {ι : Type*} [Fintype ι] [DecidableEq ι] (m k : ℕ) (hk : 1 ≤ k)
    (H : Fin m → Matrix ι ι ℂ) (h : ℝ) (hH : IsHamFamily H h) (t ϵ β : ℝ) (ht : 0 ≤ t)
    (hϵ : 0 < ϵ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let L : ℕ := ⌈Real.exp ((1 + Real.log eta / 2 +
      Real.log (2 * (2 * (k : ℝ)) ^ ((5 : ℝ) / 2)) / (2 * k)) * ((k : ℝ) + 1))⌉₊
    let ϵt : ℝ := min (min 1 ϵ) (min β (m * h * t * (k : ℝ) ^ (-(4 * (k : ℝ)))))
    let r : ℕ := ⌈max ((4 * m * (5 / 3 : ℝ) ^ (k - 1) * h * t) ^ (1 + 1 / (4 * (k : ℝ))) /
      (ϵt / 5) ^ (1 / (4 * (k : ℝ)))) (13 * Real.log (2 / β))⌉₊
    (∀ ψ : ι → ℂ, SparseHamSim.IsUnitVec ψ →
      1 - β ≤ secIVGoodProb false (coeffCorr k (nodes k L)) (mpfUnitaries H k (nodes k L))
        (t / r) r (evolU H t) ϵ ψ) ∧
    (secIVMaxExps m k (nodes k L) (t / r) r : ℝ) ≤
      1000 * m * (5 : ℝ) ^ (k - 1) * (k : ℝ) ^ ((9 : ℝ) / 4) *
        Real.exp ((1 + Real.log eta / 2) * k) * r := by sorry

end HamSimLCU
