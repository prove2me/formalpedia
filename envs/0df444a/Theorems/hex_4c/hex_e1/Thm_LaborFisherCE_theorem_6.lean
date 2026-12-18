-- Prove2me | Theorems.hex_4c.hex_e1.Thm_LaborFisherCE_theorem_6
-- name    : LaborFisherCE.theorem_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:48.386036+00:00
-- url     : https://prove2.me/theorems/4ce17fd5-9d72-53b3-a6d1-a81de8646cdc
-- title:
--   Theorem 6 (First welfare theorem) — under Assumption 2 every CE allocation is nonzero and Pareto optimal (corrected: strict quasiconcavity for x ≠ y)
-- statement:
--   Let a labor market with general utilities and disutilities satisfy the standing assumptions and Assumption 2. Then for every competitive equilibrium $(p,x,y)$, the allocation $(x,y)$ is Pareto optimal and $(x,y)\ne(0,0)$.
--
--   Differences from the source:
--   - generalization: Definitions 3–4 and continuity for functions on ℝ^k (p. 21) → required only on ℝ^k_+ (`orthant k`): StronglyIncreasing, LocallyNonSatiated, ContinuousOn on the orthant, quasi(con)cavity on the orthant; reason: every bundle an agent consumes lies in ℝ^k_+ and the CE and Pareto conditions only evaluate u, d there; a function with the printed property on ℝ^k has it on ℝ^k_+, so the Lean statement specializes to the printed one
--   - correction: strictly quasiconcave: f(λx+(1−λ)y) > min{f(x), f(y)} for any x, y ∈ S, λ ∈ (0,1) (Definition 5, p. 21) → the same inequality for x ≠ y; reason: as printed, x = y forces f(x) > f(x), so no function is strictly quasiconcave and Assumption 2 would be unsatisfiable (the statement vacuous); x ≠ y is the standard definition the proof of Theorem 9 uses (p. 25). Excluded cases: none (only the impossible x = y instance is removed)
--   - encoding: a nonzero allocation (x, y) → (x, y) ≠ (0, 0); reason: same meaning
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Theorem 6, p. 21

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_ef.hex_0c.Def_LaborFisherCE_Preferences

/-!
# Theorem 6 (First welfare theorem)

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Theorem 6, p. 21 (proof pp. 21–22).

**Formalization Note.**
* General (dis)utilities under Assumption 2 (p. 21), with Definitions 3–5 required on `ℝ^k_+`,
  the agents' consumption set (the paper writes them for functions on `ℝ^k`; the printed
  properties on `ℝ^k` imply these), and strict quasiconcavity for `x ≠ y` (as printed, `x = y`
  would make the notion empty).
* "Nonzero" is `(x, y) ≠ (0, 0)`; Pareto optimality is Definition 6 (feasibility with excess
  supply allowed, p. 21).
* Hypotheses also include the standing assumptions (`n, m, k ≥ 1`, `B_i, E_j > 0`,
  `Σ B = Σ E`; pp. 8–9).
-/

namespace LaborFisherCE

/-- **Theorem 6 (First welfare theorem)** (arXiv:2606.15060v1, p. 21): under Assumption 2, for
every competitive equilibrium `(p, x, y)` the allocation `(x, y)` is nonzero and Pareto
optimal. -/
theorem theorem_6 {n m k : ℕ} (M : Market n m k) (hM : M.Standing) (hA2 : M.Assumption2)
    (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ) (hCE : M.IsCE p x y) :
    M.IsParetoOptimal x y ∧ (x, y) ≠ (0, 0) := by sorry

end LaborFisherCE
