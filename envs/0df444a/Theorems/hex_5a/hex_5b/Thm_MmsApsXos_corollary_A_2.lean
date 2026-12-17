-- Prove2me | Theorems.hex_5a.hex_5b.Thm_MmsApsXos_corollary_A_2
-- name    : MmsApsXos.corollary_A_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:30:45.575234+00:00
-- url     : https://prove2.me/theorems/5a5b9447-4956-58a4-acf0-7a62ed496d15
-- title:
--   Per-step decrease bound for Algorithm 2
-- statement:
--   In the setting of Appendix A (one XOS valuation, a normal-form APS-partition with entitlement $1/n$, small items, $0<\alpha\le1/3$), let $i\in[n]$ and suppose that at step $i$ of Algorithm 2, $\beta_i\ge\beta$ for some $\beta>\alpha$. Then (1) if $\alpha\le3/11$: $\beta_{i+1}\ge\bigl(1-\frac{1-\alpha}{2(\beta-\alpha)n}\bigr)\beta_i$; (2) if $3/11\le\alpha<1/3$ and $\beta\ge3\alpha$: $\beta_{i+1}\ge\bigl(1-\frac{2(1-3\alpha)}{(\beta-12\alpha+3)n}\bigr)\beta_i$; (3) if $\alpha\ge3/11$ and $\beta<3\alpha$: $\beta_{i+1}\ge\bigl(1-\frac{4\alpha}{3(\beta-\alpha)n}\bigr)\beta_i$. This holds for every run of Algorithm 2.
--
--   Differences from the source:
--   - encoding: β ≥ α → β > α; reason: at β = α the printed bounds divide by zero (the bound is vacuous there)
--   - encoding: case 2 for α ≥ 3/11 (with the Appendix A standing α ≤ 1/3) → case 2 for 3/11 ≤ α < 1/3; reason: at α = 1/3, β ≥ 3α forces β = 1 and the printed bound is 0/0
--   - reading: an APS partition satisfying Lemma A.2 (v(S) = v_S(S) for a linear v_S on S) → normal-form APS-partition with v additive on the subsets of each support set; reason: the proofs use exactly this ("v_j acts like an additive function on all S_j", p. 37; Lemma A.4, p. 23)
--   - encoding: Algorithm 2 with unspecified ties and sub-bundles → every run (IsAlg2Run) of i steps; reason: the paper's statement is about whichever run the algorithm makes
--   - reading: α unrestricted in the statement → 0 < α ≤ 1/3, and Algorithm 2's input (an XOS valuation whose items are all small, v(e) < α, Claim A.1) as hypotheses; reason: Appendix A's standing assumptions ('Since we consider α ≤ 1/3', p. 22; Algorithm 2's input, p. 22) and α an approximation ratio in (0, 1] (p. 3)
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Corollary A.2, p. 27

import Mathlib
import Definitions.hex_36.hex_ab.Def_MmsApsXos_Algorithm2

namespace MmsApsXos

/-- **Corollary A.2** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1,
Corollary A.2, p. 27). Let `i ∈ [n]` and suppose that at step `i` of Algorithm 2 the value `β_i`
is at least `β`, for some `β ≥ α`. Then
1. if `α ≤ 3/11`: `β_{i+1} ≥ (1 − (1−α)/(2(β−α)n))·β_i`;
2. if `α ≥ 3/11` and `β ≥ 3α`: `β_{i+1} ≥ (1 − 2(1−3α)/((β−12α+3)n))·β_i`;
3. if `α ≥ 3/11` and `β < 3α`: `β_{i+1} ≥ (1 − 4α/(3(β−α)n))·β_i`.

**Formalization Note.** Setting of Appendix A (pp. 20–22): one XOS valuation `v`, an
APS-partition `lam` of `M = Fin m` with entitlement `1/n` in the normal form of Lemma A.2, small
items (Claim A.1), and `0 < α ≤ 1/3` ("we consider α ≤ 1/3", p. 22). A run of `i` steps of
Algorithm 2 is `Ms 0, …, Ms i`; the paper's `β_i` and `β_{i+1}` are `alg2Beta v lam (Ms (i-1))`
and `alg2Beta v lam (Ms i)`. The statement holds for every run (ties and Lemma A.3 sub-bundles
arbitrary). `β > α` and, in case 2, `α < 1/3` exclude only the values where the printed bound
divides by zero. -/
theorem corollary_A_2 {n m : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 3)
    (v : Finset (Fin m) → ℝ) (hv : DSICHardRev.IsXOS v) (lam : Finset (Fin m) → ℝ)
    (hlam : IsNormalAPSPartition Finset.univ v (1 / (n : ℝ)) lam)
    (hsmall : SmallItems Finset.univ v α)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) (Ms : ℕ → Finset (Fin m))
    (hrun : IsAlg2Run v lam α i Ms) (β : ℝ) (hβα : α < β)
    (hβ : β ≤ alg2Beta v lam (Ms (i - 1))) :
    (α ≤ 3 / 11 →
      (1 - (1 - α) / (2 * (β - α) * n)) * alg2Beta v lam (Ms (i - 1)) ≤
        alg2Beta v lam (Ms i)) ∧
    (3 / 11 ≤ α → α < 1 / 3 → 3 * α ≤ β →
      (1 - 2 * (1 - 3 * α) / ((β - 12 * α + 3) * n)) * alg2Beta v lam (Ms (i - 1)) ≤
        alg2Beta v lam (Ms i)) ∧
    (3 / 11 ≤ α → β < 3 * α →
      (1 - 4 * α / (3 * (β - α) * n)) * alg2Beta v lam (Ms (i - 1)) ≤
        alg2Beta v lam (Ms i)) := by sorry

end MmsApsXos
