-- Prove2me | Theorems.hex_ad.hex_e4.Thm_KDistinctLB_theorem_6_15
-- name    : KDistinctLB.theorem_6_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:30.443134+00:00
-- url     : https://prove2.me/theorems/ade412e2-7c87-559e-9fa7-2d5ffeac6442
-- title:
--   Theorem 6.15 — $k$-Distinctness knowledge: $\|\Upsilon^+_k\psi_t\|=O\bigl((t^{2^k-1}/n^{3\cdot2^{k-2}-1})^{1/2^{k-1}}\bigr)$
-- statement:
--   Fix $k\ge2$ and $c_0>0$. There is $C$ such that for the $k$-Distinctness collection $M_k$ of Section 6.1 (the orbit of $\mu_k$, uniformly distributed, relaxed setting), every algorithm and every $t\le n$,
--   $$\|\Upsilon^+_k\psi'_t\|=\|\Upsilon^+_k\psi_t\|\le C\Bigl(\frac{t^{2^k-1}}{n^{3\cdot2^{k-2}-1}}\Bigr)^{1/2^{k-1}} .$$
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: O(·) / Ω(·) bounds → explicit constants quantified before n, q, the partition, the algorithm, t and the vectors, depending only on the quantities the statement treats as constants; reason: planning convention for asymptotic statements (BRIEF standing assumptions)
--   - reading: μ_k contains exactly one k-block, all other blocks are smaller, and Ω(n) ℓ-blocks for all ℓ ∈ [k−1] → IsKDistBase k c₀ h: the highlighted block of h is a k-block, every other block has size < k, and there are at least c₀ n blocks of size ℓ for every ℓ ∈ [k−1]; reason: Ω(n) read as an explicit constant c₀ > 0 quantified before n
--   - encoding: M_k: the orbit of μ_k with L⁺_μ the supersets of its only k-block → the orbit of the highlighted partition (μ_k, k-block) with L⁺_μ the supersets of the highlighted block; reason: p. 35: for M_k there is no difference between the highlighted and unhighlighted versions
--   - reading: for every t → for every t ≤ n; reason: the standing assumption T ≤ n of p. 11; the proof uses ((t+1)/n)^α ≤ 1 (p. 44)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 44, Theorem 6.15

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

universe u v w

namespace KDistinctLB

/-- **Theorem 6.15** (arXiv:2604.05133v2, p. 44). For `k ≥ 2` and `c₀ > 0` there is `C` such that,
for the `k`-Distinctness collection `M_k` of Section 6.1 (uniform), every algorithm and every
`t ≤ n` (the standing assumption `t ≤ T ≤ n`):
`‖Υ⁺_kψ'_t‖ = ‖Υ⁺_kψ_t‖ ≤ C (t^{2^k−1} / n^{3·2^{k−2}−1})^{1/2^{k−1}}`. -/
theorem theorem_6_15 :
    ∀ (k : ℕ), 2 ≤ k → ∀ c₀ : ℝ, 0 < c₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], ∀ (h : HPart n), IsKDistBase k c₀ h →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (R : Type v) [Fintype R]
        (A : QueryAlg n q W R) (t : ℕ), t ≤ n →
        ‖app (liftA ((hlUniform (q := q) (Mcoll h k k)).knowOp (hlKS (Mcoll h k k))))
            (A.psi' t)‖ =
            ‖app (liftA ((hlUniform (q := q) (Mcoll h k k)).knowOp (hlKS (Mcoll h k k))))
              (A.psi t)‖ ∧
          ‖app (liftA ((hlUniform (q := q) (Mcoll h k k)).knowOp (hlKS (Mcoll h k k))))
              (A.psi t)‖ ≤
            C * ((t : ℝ) ^ ((2 : ℝ) ^ k - 1) / (n : ℝ) ^ (3 * (2 : ℝ) ^ (k - 2) - 1)) ^
              (1 / (2 : ℝ) ^ (k - 1)) := by sorry

end KDistinctLB
