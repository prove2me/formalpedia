-- Prove2me | Theorems.hex_62.hex_1b.Thm_KDistinctLB_section_6_6_success_bound
-- name    : KDistinctLB.section_6_6_success_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:41.091733+00:00
-- url     : https://prove2.me/theorems/621bb1f4-e0d2-5d22-ba27-b5564f5a07e5
-- title:
--   Section 6.6 — relaxed $k$-Distinctness success probability $O\bigl(1/n+(T^{2^k-1}/n^{3\cdot2^{k-2}-1})^{1/2^{k-2}}\bigr)$
-- statement:
--   Fix $k\ge2$ and $c_0>0$. There is $C$ such that every quantum algorithm solving $k$-Distinctness in the relaxed setting of Definition 4.3 — the partition into equal elements uniform over the orbit of $\mu_k$ of Section 6.1, the algorithm outputting a $k$-subset — with $T$ queries has success probability at most
--   $$C\Bigl(\frac1n+\Bigl(\frac{T^{2^k-1}}{n^{3\cdot2^{k-2}-1}}\Bigr)^{1/2^{k-2}}\Bigr).$$
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: O(·) / Ω(·) bounds → explicit constants quantified before n, q, the partition, the algorithm, t and the vectors, depending only on the quantities the statement treats as constants; reason: planning convention for asymptotic statements (BRIEF standing assumptions)
--   - reading: μ_k contains exactly one k-block, all other blocks are smaller, and Ω(n) ℓ-blocks for all ℓ ∈ [k−1] → IsKDistBase k c₀ h: the highlighted block of h is a k-block, every other block has size < k, and there are at least c₀ n blocks of size ℓ for every ℓ ∈ [k−1]; reason: Ω(n) read as an explicit constant c₀ > 0 quantified before n
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 45, Unnumbered success-probability bound (Section 6.6, PDF 45) (unnumbered display after the proof of Theorem 6.15)

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

universe u v w

namespace KDistinctLB

/-- **Unnumbered success bound** (arXiv:2604.05133v2, Section 6.6, p. 45). For `k ≥ 2` and
`c₀ > 0` there is `C` such that any quantum algorithm solving `k`-Distinctness in the relaxed
setting of Definition 4.3 (types: the orbit of `μ_k` as in Section 6.1, uniform; responses the
`k`-subsets) using `T` queries has success probability at most
`C (1/n + (T^{2^k−1} / n^{3·2^{k−2}−1})^{1/2^{k−2}})`. -/
theorem section_6_6_success_bound :
    ∀ (k : ℕ), 2 ≤ k → ∀ c₀ : ℝ, 0 < c₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], ∀ (h : HPart n), IsKDistBase k c₀ h →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (A : QueryAlg n q W (KSub n k)) (T : ℕ),
        (kEqOrbit (q := q) k h.1).successProb A T ≤
          C * (1 / (n : ℝ) +
            ((T : ℝ) ^ ((2 : ℝ) ^ k - 1) / (n : ℝ) ^ (3 * (2 : ℝ) ^ (k - 2) - 1)) ^
              (1 / (2 : ℝ) ^ (k - 2))) := by sorry

end KDistinctLB
