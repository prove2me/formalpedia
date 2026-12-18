-- Prove2me | Theorems.hex_63.hex_c7.Thm_ShapleyFair_theorem_4_5
-- name    : ShapleyFair.theorem_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:01.138602+00:00
-- url     : https://prove2.me/theorems/63c7bff5-823d-5cc1-abf1-18a44de86677
-- title:
--   Theorem 4.5 — exact type bounds and the k/4 hard family
-- statement:
--   For every nonnegative linear instance with at most $k\ge1$ distinct valuation vectors, the Section 4 algorithm's allocation (agent $i$ receives $\phi_i(e)/(v_i(e)\alpha_e)$ of item $e$, $\alpha_e=\sum_{j:v_j(e)\ne0}\phi_j(e)/v_j(e)$) is feasible and $k$-SVF; the algorithm takes $m(n^2+8n+2)$ unit-cost steps, a polynomial in $n+m$. Conversely, for every $k\ge1$ and $n\ge2^k$, the paper's geometric single-item instance has exactly $k$ types and every feasible $\alpha$-SVF allocation satisfies $\alpha\ge k/4$.
--
--   Differences from the source:
--   - reading: asymptotically tight for k = o(ln n) → the proof's explicit family for every k ≥ 1 and n ≥ 2^k, with lower bound k/4; reason: this is the quantitative content proved on pp. 17-18.
--   - generalization: there exists a polynomial-time algorithm computing a k-SVF allocation → the specific allocation linearAlgAllocation (agent i gets ϕ_i(e)/(v_i(e)·α_e) of item e, α_e = Σ_{j: v_j(e) ≠ 0} ϕ_j(e)/v_j(e), the p. 19 algorithm applied item by item via Observation 4.4) is feasible and k-SVF; reason: a specific algorithm with the guarantee witnesses the existence claim; its per-item ratio α_e is the least single-item SVF factor (pp. 18-20), so it meets every bound the paper proves.
--   - reading: polynomial-time algorithm, with no machine model → linearAlgCost n m = m(n² + 8n + 2) unit-cost real-arithmetic steps (sorting, the Corollary 4.3 recursion, α_e, the bundles), bounded by c(n + m + 1)^d; reason: the paper counts these steps on p. 16 (O(n) per item after sorting, O(mn) overall); unit-cost real arithmetic is the only model in which its real-valued inputs make sense.
-- source:
--   arXiv:2606.16743v1, Theorem 4.5, pp. 17-18

import Definitions.hex_9d.hex_39.Def_ShapleyFair_LinearModel

noncomputable section

namespace ShapleyFair

/-- Theorem 4.5: the Section 4 algorithm's allocation is feasible and `k`-SVF, it runs in
polynomially many unit-cost steps (`linearAlgCost`), and the `k/4` hard family. -/
theorem theorem_4_5 :
    (∀ {n m k : ℕ}, 0 < n → 1 ≤ k →
      ∀ a : Fin n → Fin m → ℝ, (∀ i e, 0 ≤ a i e) →
      typeCount a ≤ k →
      Feasible (linearAlgAllocation a) ∧
        IsSVF (linearInstance a) (k : ℝ) (linearAlgAllocation a)) ∧
    (∃ c d : ℕ, ∀ n m : ℕ, linearAlgCost n m ≤ c * (n + m + 1) ^ d) ∧
    (∀ k n : ℕ, 1 ≤ k → 2 ^ k ≤ n →
      let a : Fin n → Fin 1 → ℝ := fun i _ => fewTypeHardValue k i
      typeCount a = k ∧
        ∀ x : Allocation n 1, ∀ α : ℝ,
          Feasible x → IsSVF (fewTypeHardInstance k n) α x → (k : ℝ) / 4 ≤ α) := by sorry

end ShapleyFair
