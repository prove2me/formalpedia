-- Prove2me | Theorems.hex_b2.hex_86.Thm_LaborFisherCE_proposition_1
-- name    : LaborFisherCE.proposition_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:27.27256+00:00
-- url     : https://prove2.me/theorems/b2862862-fbec-57ca-84cc-8e6c65198056
-- title:
--   Proposition 1 — at a competitive equilibrium users buy only MBB tasks and workers perform only MPB tasks (corrected: index typos)
-- statement:
--   Let $(p,x,y)$ be a competitive equilibrium of a linear labor market satisfying the standing assumptions and Assumption 1. Then for every user $i$, worker $j$ and task $\ell$:
--   * if $x_{i\ell}>0$ then $\ell\in\arg\max_{\ell'}v_{i\ell'}/p_{\ell'}$;
--   * if $y_{j\ell}>0$ then $\ell\in\arg\min_{\ell'}c_{j\ell'}/p_{\ell'}$.
--
--   Differences from the source:
--   - correction: for any i ∈ [n], j ∈ [m], k ∈ [n]; argmin_{ℓ′} c_iℓ′/p_ℓ′ → for all users i, workers j and tasks ℓ; argmin_{ℓ′} c_jℓ′/p_ℓ′; reason: typos: the quantified index is the task ℓ ∈ [k] (k is the number of tasks) and the worker's data are c_j·; the statement's own variables x_iℓ, y_jℓ fix the reading (PDF 9). Excluded cases: none
--   - encoding: ℓ ∈ argmax_{ℓ′} v_iℓ′/p_ℓ′ (resp. argmin c_jℓ′/p_ℓ′) → IsMBB M.v p i ℓ: v_iℓ′/p_ℓ′ ≤ v_iℓ/p_ℓ for all ℓ′ (resp. IsMPB); reason: membership in the argmax/argmin of a finite family
--   - reading: Assumption 1 not repeated in the statement → hypothesis `M.Assumption1` (and v, c ≥ 0 from Definition 1); reason: p. 9: 'we will assume that they hold throughout the paper'; without it equilibrium prices may vanish and the ratios v/p, log c are undefined
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Proposition 1, p. 9

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_50.hex_b3.Def_LaborFisherCE_MBBGraph

/-!
# Proposition 1 — at a competitive equilibrium users buy MBB tasks and workers perform MPB tasks

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Proposition 1, p. 9.

**Formalization Note.**
* The printed quantifier "`k ∈ [n]`" is a typo for `ℓ ∈ [k]`, and "`c_iℓ'/p_ℓ'`" for
  `c_jℓ'/p_ℓ'` (worker `j`'s data); both are corrected.
* `ℓ ∈ argmax_{ℓ'} v_iℓ'/p_ℓ'` is `IsMBB M.v p i ℓ` (`v_iℓ'/p_ℓ' ≤ v_iℓ/p_ℓ` for all `ℓ'`), and
  `ℓ ∈ argmin_{ℓ'} c_jℓ'/p_ℓ'` is `IsMPB M.c p ℓ j`.
* Hypotheses: the standing assumptions and Assumption 1 (assumed throughout the paper, p. 9).
  Under them every equilibrium price is positive (Proposition 2), so the ratios are the printed
  ones and Lean's division by zero never occurs.
-/

namespace LaborFisherCE

/-- **Proposition 1** (arXiv:2606.15060v1, p. 9): at every competitive equilibrium `(p, x, y)`,
`x_iℓ > 0` implies `ℓ ∈ argmax_{ℓ'} v_iℓ'/p_ℓ'` and `y_jℓ > 0` implies
`ℓ ∈ argmin_{ℓ'} c_jℓ'/p_ℓ'`. -/
theorem proposition_1 {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing)
    (hA : M.Assumption1) (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ)
    (hCE : M.IsCE p x y) :
    (∀ i ℓ, 0 < x i ℓ → IsMBB M.v p i ℓ) ∧ ∀ j ℓ, 0 < y j ℓ → IsMPB M.c p ℓ j := by sorry

end LaborFisherCE
