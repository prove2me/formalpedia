-- Prove2me | Theorems.hex_9b.hex_2a.Thm_ScreeningFrontiers_fin_downward_sufficiency
-- name    : ScreeningFrontiers.fin_downward_sufficiency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:56:24.739288+00:00
-- url     : https://prove2.me/theorems/9b2a4730-f7cc-501d-9edb-0b0a1e44905b
-- title:
--   Finite downward sufficiency (Lemmas 2–3)
-- statement:
--   Consider finitely many types $t_0 < t_1 < \dots < t_{n-1}$ with masses $\mu_i \ge 0$ and welfare weights $\lambda_i \ge 0$ that are nonincreasing in $i$ and satisfy $\sum_i \mu_i \lambda_i \le \sum_i \mu_i$. The allocations $a_0, \dots, a_{n-1}$ come from a family that is totally preordered by a relation $\preceq$. The values $w(a, t)$ are nondecreasing in the type, and $w(b, \cdot) - w(a, \cdot)$ is nondecreasing along the types whenever $a \preceq b$ (weakly increasing differences).
--
--   Suppose the mechanism $(a_i, p_i)$ satisfies every downward IC constraint and every IR constraint:
--   $$w(a_j, t_i) - p_j \le w(a_i, t_i) - p_i \quad (j < i), \qquad w(a_i, t_i) - p_i \ge 0 .$$
--   Then there is a reassignment $b_i = a_{\sigma(i)}$ of the same allocations with $b_0 \preceq b_1 \preceq \dots \preceq b_{n-1}$ such that
--   $$\sum_i \mu_i\bigl(\lambda_i (w(a_i,t_i) - p_i) + p_i\bigr) \;\le\; \sum_i \mu_i \Bigl( w(b_i, t_i) - (1-\lambda_i) \sum_{j<i} \bigl(w(b_j, t_{j+1}) - w(b_j, t_j)\bigr) \Bigr).$$
--   The right-hand side is the objective of the monotone assignment $b$ when the lowest type's IR constraint and every local downward IC constraint bind.
--
--   This is the finite-type core of the generalized downward sufficiency theorem (Theorem 5): the downward IC program has a monotone optimal solution (Lemma 2) whose local downward constraints can be made binding (Lemma 3).
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 2 and Lemma 3 (p. 25–26), proofs in Appendix A.1.3, pp. 49–54

import Mathlib

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Finite downward sufficiency** (arXiv:2602.20087v2, Lemmas 2–3 and the finite-type part of
Theorem 5, pp. 25–26 and 49–54). Types `t 0 < ⋯ < t (n-1)` carry masses `μ i ≥ 0` and welfare
weights `lam i ≥ 0` that are nonincreasing with `∑ μ lam ≤ ∑ μ`. Allocations `a i` come from a
totally preordered family (`le`) along which the values `w` have weakly increasing differences and
are nondecreasing in the type. If `(a,p)` satisfies all downward IC and IR constraints, then some
reassignment `b i = a (σ i)` of the same allocations, monotone along `le`, with the payments making
every local downward IC constraint bind and the lowest type's IR bind, yields a weakly higher
objective. -/
theorem fin_downward_sufficiency {β : Type*} (n : ℕ) (t μ lam : ℕ → ℝ)
    (ht : ∀ i j, i < j → j < n → t i < t j)
    (hμ : ∀ i < n, 0 ≤ μ i) (hlam0 : ∀ i < n, 0 ≤ lam i)
    (hlam : ∀ i j, i ≤ j → j < n → lam j ≤ lam i)
    (hsum : ∑ i ∈ Finset.range n, μ i * lam i ≤ ∑ i ∈ Finset.range n, μ i)
    (w : β → ℝ → ℝ) (le : β → β → Prop) (a : ℕ → β)
    (hrefl : ∀ i < n, le (a i) (a i))
    (htrans : ∀ i < n, ∀ j < n, ∀ k < n, le (a i) (a j) → le (a j) (a k) → le (a i) (a k))
    (htot : ∀ i < n, ∀ j < n, le (a i) (a j) ∨ le (a j) (a i))
    (hID : ∀ i < n, ∀ j < n, le (a i) (a j) → ∀ k l, k ≤ l → l < n →
      w (a j) (t k) - w (a i) (t k) ≤ w (a j) (t l) - w (a i) (t l))
    (hmono : ∀ i < n, ∀ k l, k ≤ l → l < n → w (a i) (t k) ≤ w (a i) (t l))
    (p : ℕ → ℝ)
    (hdic : ∀ i < n, ∀ j < i, w (a j) (t i) - p j ≤ w (a i) (t i) - p i)
    (hir : ∀ i < n, 0 ≤ w (a i) (t i) - p i) :
    ∃ σ : ℕ → ℕ, (∀ i < n, σ i < n) ∧ (∀ i j, i ≤ j → j < n → le (a (σ i)) (a (σ j))) ∧
      ∑ i ∈ Finset.range n, μ i * (lam i * (w (a i) (t i) - p i) + p i) ≤
        ∑ i ∈ Finset.range n, μ i * (w (a (σ i)) (t i) - (1 - lam i) *
          ∑ j ∈ Finset.range i, (w (a (σ j)) (t (j + 1)) - w (a (σ j)) (t j))) := by sorry

end ScreeningFrontiers
