-- Prove2me | Theorems.hex_b5.hex_07.Thm_ScreeningFrontiers_grid_representatives
-- name    : ScreeningFrontiers.grid_representatives
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:50.762537+00:00
-- url     : https://prove2.me/theorems/b507a078-979c-518f-a02d-d2c59b7fbcb4
-- title:
--   Representative types for a fine partition of the type space
-- statement:
--   Let $\mu$ be a probability measure concentrated on a nonempty compact set $T \subseteq \mathbb R$. Let $N$ be a $\mu$-null set whose complement is dense in $T$, let $g$ be $\mu$-integrable, and let $\delta > 0$. Then there are:
--
--   1. finitely many representative types $r_0 < r_1 < \dots < r_{n-1}$ in $T \setminus N$;
--   2. a measurable cell assignment $\kappa : \mathbb R \to \mathbb N$ with $\kappa(t) < n$ and $|t - r_{\kappa(t)}| \le \delta$ for every $t \in T$;
--
--   such that the cell masses $m_i = \mu\{\kappa = i\}$ sum to one and
--   $$\int g\, d\mu \;\le\; \sum_{i<n} m_i\, g(r_i).$$
--
--   This is the discretization step behind the finite approximation of the type space: a fine partition with well-chosen representatives loses no objective value.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 6 (Finite Approximation) and its proof, Appendix A.1.5, pp. 56–60

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Representative types for a fine partition** (the discretization step behind the finite
approximation, arXiv:2602.20087v2, Lemma 6, pp. 56–60). Let `μ` be a probability measure
concentrated on a compact set `T ⊆ ℝ`, `N` a `μ`-null set whose complement is dense in `T`, `g`
a `μ`-integrable function and `δ > 0`. Then `T` can be partitioned into finitely many measurable
cells `{cell = i}`, `i < n`, each containing a representative type `r i ∈ T \ N` within distance
`δ` of every type of its cell, with the representatives strictly increasing, such that the
cell-mass-weighted values at the representatives dominate the integral:
`∫ g dμ ≤ ∑ μ(cell = i) · g(r i)`. -/
theorem grid_representatives (T : Set ℝ) (hT : IsCompact T) (hTne : T.Nonempty)
    (μ : Measure ℝ) (hμ : IsTypeDistribution T μ) (N : Set ℝ) (hN : μ N = 0)
    (hdense : ∀ t ∈ T, ∀ ε > 0, ∃ s ∈ T, s ∉ N ∧ |s - t| < ε)
    (g : ℝ → ℝ) (hg : Integrable g μ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (r : ℕ → ℝ) (cell : ℝ → ℕ), 0 < n ∧
      (∀ i j, i < j → j < n → r i < r j) ∧ (∀ i < n, r i ∈ T ∧ r i ∉ N) ∧
      Measurable cell ∧ (∀ t ∈ T, cell t < n ∧ |t - r (cell t)| ≤ δ) ∧
      ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal = 1 ∧
      ∫ t, g t ∂μ ≤ ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * g (r i) := by sorry

end ScreeningFrontiers
