-- Prove2me | Theorems.hex_c4.hex_88.Thm_InventoryExperimentBias_proposition_1
-- name    : InventoryExperimentBias.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:33:00.830824+00:00
-- url     : https://prove2.me/theorems/c488c55d-afe0-5232-9e11-3c7c7eb0ab41
-- title:
--   Proposition 1 — modified-newsvendor maximizers and KKT solution (corrected: maximizer interval at flat CDF levels)
-- statement:
--   For a period with nonnegative opening inventories $I_n$ with $\sum_n I_n\le B$ and integrable demand laws with CDFs $F_n$, and every multiplier $\lambda\ge0$, the maximizers of the item Lagrangian $(m_n-\lambda)s-M_n\mathbb E(s-D_n)^+$ over $s\ge I_n$ are exactly: for $0\le\lambda<m_n$, the values $\max\{I_n,x\}$ with $F_n(x^-)\le (m_n-\lambda)/M_n\le F_n(x)$, which is the single value $\max\{I_n,F_n^{-1}((m_n-\lambda)/M_n)\}$ unless $F_n$ is flat at that level; for $\lambda=m_n$, the interval $[I_n,\max\{I_n,F_n^{-1}(0)\}]$ with $F_n^{-1}(0)=\inf\{s:F_n(s)>0\}$; for $\lambda>m_n$, only $I_n$. Moreover there are $\lambda^*\ge0$ and selections $S^*_n$ from these sets with $\sum_nS^*_n\le B$ and $\lambda^*(B-\sum_nS^*_n)=0$, and $S^*$ solves problem (2).
--
--   Differences from the source:
--   - correction: for 0 ≤ λ < m_n the item-level maximizer is the single value max{I_n, F⁻¹((m_n−λ)/M_n)}, and λ* with a selection from these sets satisfies (3b) → for 0 ≤ λ < m_n the maximizer set is {max{I_n, x} : F(x⁻) ≤ (m_n−λ)/M_n ≤ F(x)} (lawMaximizers via DemandLaw.newsvendorTargets); the λ = m_n and λ > m_n sets and the existence of λ* and an optimal KKT selection are kept; reason: false as printed for a CDF that is flat at the critical level: N = 1, I = 0, B = 1/2, b = 2, c = h = 0, D uniform on {0, 1}; at λ = 1 every s ∈ [0, 1] maximizes the Lagrangian, and with the printed sets no λ ≥ 0 satisfies (3b) (the optimum S* = 1/2 needs λ* = 1, where the printed set is {0}); the proof (PDF p. 24) solves F(s) = q, which presumes F continuous and strictly increasing there; the corrected set also handles q = 1 with unbounded support (h = 0, λ = 0), where no maximizer exists and the printed max{I, +∞} is not a real number; excluded cases: none, the corrected set equals the printed singleton whenever F is not flat at the level (in particular for the uniform laws used in Sections 2.3-4)
--   - reading: opening inventory I_{n,t} of a feasible period → hypothesis 0 ≤ I_n; reason: inventory levels are nonnegative in the model (I_{n,1} = 0 and I_{n,t+1} = (·)⁺, PDF p. 6); with it a lower support F⁻¹(0) = −∞ and Lean’s value 0 for the unbounded infimum give the same set [I_n, I_n]
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Proposition 1, pp. 5-6

import Definitions.hex_07.hex_4b.Def_InventoryExperimentBias_MyopicProblem

open scoped BigOperators

namespace InventoryExperimentBias

/-- Proposition 1 (corrected at flat CDF levels): exact item Lagrangian maximizer sets in all
three multiplier regimes for nonnegative opening inventories, and an optimal KKT selection for
the shared-capacity problem. For `0 ≤ λ < m_n` the maximizer set is the `max (I_n, ·)`-image of
the newsvendor-target interval, which is the printed singleton unless the CDF is flat at level
`(m_n-λ)/M_n`. -/
theorem proposition_1 {N T : ℕ} (hN : 0 < N) (M : System N T)
    (I : Fin N → ℝ) (hI0 : ∀ n, 0 ≤ I n) (hI : (∑ n, I n) ≤ M.capacity) (D : Fin N → DemandLaw) :
    (∀ lambda, 0 ≤ lambda → ∀ n,
      {s : ℝ | I n ≤ s ∧ ∀ s', I n ≤ s' →
        itemLagrangian M D lambda n s' ≤ itemLagrangian M D lambda n s} =
        lawMaximizers M I D lambda n) ∧
    ∃ lambda : ℝ, ∃ S : Fin N → ℝ,
      0 ≤ lambda ∧ (∀ n, S n ∈ lawMaximizers M I D lambda n) ∧
      (∑ n, S n) ≤ M.capacity ∧
      lambda * (M.capacity - ∑ n, S n) = 0 ∧
      (myopicFromLaws M I D).IsOptimal S := by sorry

end InventoryExperimentBias
