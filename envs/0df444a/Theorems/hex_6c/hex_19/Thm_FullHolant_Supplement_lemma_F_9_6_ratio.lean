-- Prove2me | Theorems.hex_6c.hex_19.Thm_FullHolant_Supplement_lemma_F_9_6_ratio
-- name    : FullHolant.Supplement.lemma_F_9_6_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:31:57.533403+00:00
-- url     : https://prove2.me/theorems/6c194b93-cff4-5abc-8b18-ac575b38d075
-- title:
--   Lemma F.9.6 (connectivity step) — contraction coefficients share a positive phase
-- statement:
--   Let $V$ be a set of $n \ge 6$ variables, and assign to every two-element subset $e \subseteq V$ a nonzero complex coefficient $\lambda_e$. In Lemma F.9.6 these are the coefficients of the pair contractions $\partial_e F = \lambda_e X_{P_e}$. Suppose that for every two **disjoint** pairs $e, f$,
--
--   $$\frac{\lambda_e}{\lambda_f} \in \left\{1,\ 2,\ \tfrac12\right\}.$$
--
--   Then for any two pairs $e, f$, disjoint or not, $\lambda_e / \lambda_f$ is a positive real number. In particular, after dividing by $c = \lambda_{e_0}$ for a fixed pair $e_0$, every coefficient $\lambda_e / c$ is positive real.
--
--   The point is that the graph of disjoint pairs on $V$ is connected, with diameter at most two: since $|e \cup f| \le 4 < 6$, any two pairs have a common disjoint pair. This is the step of Lemma F.9.6 that produces the common phase used to make the central restriction real-valued.
--
--   **Formalization Note.** Pairs are `Finset (Fin n)` of cardinality two, and the ratio condition is stated without division. The nonvanishing hypothesis is kept as in the source, although the argument does not need it.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.6, first paragraph ('λe/λf = m_fe/m_ef ∈ {1, 2, 1/2}. The graph of disjoint pairs on V is connected … Every contraction of G = c⁻¹F is therefore real … with a positive coefficient'), pp.F-62–F-63 (PDF pp.80–81).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

/-- **Proof of Lemma F.9.6, connectivity step.** On `|V| ≥ 6` variables, if the contraction
coefficients of disjoint pairs have ratios in `{1, 2, 1/2}`, then any two coefficients differ by a
positive real factor. -/
theorem lemma_F_9_6_ratio (n : ℕ) (hn : 6 ≤ n) (lam : Finset (Fin n) → ℂ)
    (hlam : ∀ e : Finset (Fin n), e.card = 2 → lam e ≠ 0)
    (hrat : ∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 → Disjoint e f →
      lam e = lam f ∨ lam e = 2 * lam f ∨ 2 * lam e = lam f) :
    ∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 → ∃ r : ℝ, 0 < r ∧ lam e = r * lam f := by sorry

end FullHolant.Supplement
