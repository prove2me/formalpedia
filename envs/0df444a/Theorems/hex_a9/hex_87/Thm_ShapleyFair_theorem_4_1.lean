-- Prove2me | Theorems.hex_a9.hex_87.Thm_ShapleyFair_theorem_4_1
-- name    : ShapleyFair.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:46.451566+00:00
-- url     : https://prove2.me/theorems/a9874764-2eed-5815-ad50-383e66c3808a
-- title:
--   Theorem 4.1 — exact min bounds and three tightness families
-- statement:
--   For every nonnegative linear instance, the Section 4 algorithm's allocation is feasible and $\min\{k,\ln\gamma+1,\ln n+1\}$-SVF, where $k$ is the number of distinct valuation vectors and $\gamma\ge1$ bounds all ratios with nonzero denominator; the algorithm takes polynomially many unit-cost steps. Tightness is witnessed by the paper's three explicit families: $\ln n$, $k/4$ for $n\ge2^k$, and $H_{\gamma-1}/2$ for integer $\gamma\le n$.
--
--   Differences from the source:
--   - reading: O(min{k, ln γ, ln n}) and asymptotic tightness → one allocation at min{k, ln γ + 1, ln n + 1} plus the three explicit lower-bound families; reason: Theorems 3.1, 3.6, 4.5 and 4.6 prove these quantitative clauses.
--   - generalization: γ is the least maximum ratio → any supplied ratio bound is allowed; reason: the source value is one valid choice.
--   - generalization: there exists a polynomial-time algorithm computing a min{k, ln γ + 1, ln n + 1}-SVF allocation → the specific allocation linearAlgAllocation (agent i gets ϕ_i(e)/(v_i(e)·α_e) of item e, α_e = Σ_{j: v_j(e) ≠ 0} ϕ_j(e)/v_j(e), the p. 19 algorithm applied item by item via Observation 4.4) is feasible and min{k, ln γ + 1, ln n + 1}-SVF; reason: a specific algorithm with the guarantee witnesses the existence claim; its per-item ratio α_e is the least single-item SVF factor (pp. 18-20), so it meets every bound the paper proves.
--   - reading: polynomial-time algorithm, with no machine model → linearAlgCost n m = m(n² + 8n + 2) unit-cost real-arithmetic steps (sorting, the Corollary 4.3 recursion, α_e, the bundles), bounded by c(n + m + 1)^d; reason: the paper counts these steps on p. 16 (O(n) per item after sorting, O(mn) overall); unit-cost real arithmetic is the only model in which its real-valued inputs make sense.
-- source:
--   arXiv:2606.16743v1, Theorem 4.1, p. 15 (quantitative proofs pp. 17-20)

import Definitions.hex_9d.hex_39.Def_ShapleyFair_LinearModel
import Definitions.hex_cd.hex_ec.Def_ShapleyFair_CappedModel

noncomputable section

namespace ShapleyFair

/-- Theorem 4.1 with the proof's exact constants: one algorithm's allocation achieves
`min{k, ln γ + 1, ln n + 1}`, it runs in polynomially many unit-cost steps (`linearAlgCost`), and
the three tightness families. -/
theorem theorem_4_1 :
    (∀ {n m : ℕ}, 0 < n → ∀ a : Fin n → Fin m → ℝ,
      (∀ i e, 0 ≤ a i e) → ∀ γ : ℝ, RatioBound a γ →
      Feasible (linearAlgAllocation a) ∧
        IsSVF (linearInstance a)
          (min (typeCount a : ℝ) (min (Real.log γ + 1) (Real.log n + 1)))
          (linearAlgAllocation a)) ∧
    (∃ c d : ℕ, ∀ n m : ℕ, linearAlgCost n m ≤ c * (n + m + 1) ^ d) ∧
    (∀ n : ℕ, 0 < n → ∃ β : ℝ, 2 ≤ β ∧
      ∀ x : Allocation n 1, ∀ α : ℝ,
        Feasible x → IsSVF (exponentialCappedInstance n 1 β) α x →
          Real.log n ≤ α) ∧
    (∀ k n : ℕ, 1 ≤ k → 2 ^ k ≤ n →
      let a : Fin n → Fin 1 → ℝ := fun i _ => fewTypeHardValue k i
      typeCount a = k ∧
        ∀ x : Allocation n 1, ∀ α : ℝ,
          Feasible x → IsSVF (fewTypeHardInstance k n) α x → (k : ℝ) / 4 ≤ α) ∧
    (∀ n g : ℕ, 1 ≤ g → g ≤ n →
      let a : Fin n → Fin 1 → ℝ := fun i _ => gammaHardValue g i
      RatioBound a g ∧
        (∃ i j : Fin n, a j 0 ≠ 0 ∧ a i 0 = (g : ℝ) * a j 0) ∧
        ∀ x : Allocation n 1, ∀ α : ℝ,
          Feasible x → IsSVF (gammaHardInstance g n) α x →
            harmonicReal (g - 1) / 2 ≤ α) := by sorry

end ShapleyFair
