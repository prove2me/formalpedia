-- Prove2me | Theorems.hex_82.hex_09.Thm_RecGaussColoring_Main_T15_trial_success
-- name    : RecGaussColoring.Main.T15.trial_success
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:08:23.753173+00:00
-- url     : https://prove2.me/theorems/8209b8af-e332-5fbd-869b-e46a1d3ec248
-- title:
--   One rounding trial succeeds with probability n^{-1/(5+3c)}/32
-- statement:
--   Let $0 < c < c^\dagger$. There is $n_0$ such that the following holds for every $3$-colorable graph $G$ on $n \ge n_0$ vertices with maximum degree at most $n^{3(1+c)/(5+3c)}$. Let $W$ be a symmetric, positive semidefinite rational matrix with unit diagonal and $|W_{ij} + \tfrac12| \le 1/n^2$ on edges. Let $t > 0$ satisfy $\bar\Phi(t) = n^{-1/(5+3c)}$, and let $\tilde t$ be rational with $|\tilde t - t| \le 1/n^3$.
--
--   Consider one trial of `RecGaussColoring_T15_Alg` with input $W$ and threshold $\tilde t$: exact $LDL^{\mathsf T}$ factorization, approximate square roots, $n$ samples of the Lemma 7.3 sampler on $b = 12\,\mathrm{size}(n)+12$ bits each, selection $\{i : \tilde t \le (\tilde M\tilde\xi)_i\}$, and removal of a greedy maximal matching. Its output set has size at least $\tfrac1{16} n^{(4+3c)/(5+3c)}$ for at least a fraction
--   $$\frac1{32}\, n^{-1/(5+3c)}$$
--   of the $2^{nb}$ coin strings.
--
--   **Formalization Note.** The trial reads the coin bits $0,\dots,nb-1$. Suggested proof: couple with the exact Gaussian process $Z = M\xi$, where $M_{ik} = L_{ik}\sqrt{D_k}$ has unit rows, using the product coupling of Lemma 7.3. Then apply `kms_expectation_approx` and Markov's inequality, and bound the probability that the two selected sets differ by $n\,(2\gamma + \mathbb E|Z_i-\tilde Z_i|/\gamma)$.
-- source:
--   Narang–Tang, Improved SDP Coloring of 3-Colorable Graphs (STOC 2027 submission #295), Theorem 1.5 (p. 5) and its proof in §3.2 (p. 21); Gaussian sampler: STOC2027BoolCSP Lemma 7.3. Per-trial success of the rounding (Markov's inequality on the §3.2 expectation, sampler coupling of Lemma 7.3).

import Definitions.hex_26.hex_7e.Def_RecGaussColoring_T15_Alg
import Definitions.hex_fc.hex_09.Def_RecGaussColoring_Main_Rounding

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.T15

/-- One trial (exact LDLᵀ, approximate square roots, Lemma 7.3 sampler, KMS step) on a sparse
3-colorable graph, fed with any PSD rational unit-diagonal matrix whose edge entries are within
`1/n²` of `-1/2` and any rational threshold `t̃` within `1/n³` of the exact threshold `t > 0`,
`Φ̄(t) = n^{-1/(5+3c)}`, outputs an
independent set of size at least `n^{(4+3c)/(5+3c)}/16` for at least a
`n^{-1/(5+3c)}/32` fraction of its coin strings. -/
theorem trial_success (c : ℝ) (hc : 0 < c) (hcD : c < cDagger) :
  ∃ n₀ : ℕ, ∀ (I : Graph3), SparseDomain (sparseExponent c) n₀ I →
    ∀ W : Matrix (Fin I.n) (Fin I.n) ℚ, Wᵀ = W → (∀ x : Fin I.n → ℚ, 0 ≤ x ⬝ᵥ W *ᵥ x) →
      (∀ i, W i i = 1) → (∀ i j, I.G.Adj i j → |((W i j : ℚ) : ℝ) + 1/2| ≤ 1 / (I.n : ℝ)^2) →
      ∀ (tq : ℚ) (t : ℝ), 0 < t → PhiTail t = (I.n : ℝ)^(-1/(5+3*c)) →
        |((tq : ℚ) : ℝ) - t| ≤ 1 / (I.n : ℝ)^3 →
        (1/32 : ℝ) * (I.n : ℝ)^(-1/(5+3*c)) ≤
          ((Finset.univ.filter fun s : Fin (trialCoins I.n) → Bool =>
              (1/16 : ℝ) * (I.n : ℝ)^((4+3*c)/(5+3*c)) ≤
                (setCard (trialSet (adjOf (encGraph I) I.n) (factor I.n W (sampBits I.n)) tq
                  (sampBits I.n) (CongruencyTU.extendCoins s) 0) : ℝ)).card : ℝ)
            / 2 ^ (trialCoins I.n) := by sorry

end RecGaussColoring.Main.T15
