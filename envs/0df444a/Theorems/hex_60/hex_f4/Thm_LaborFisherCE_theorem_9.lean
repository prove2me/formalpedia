-- Prove2me | Theorems.hex_60.hex_f4.Thm_LaborFisherCE_theorem_9
-- name    : LaborFisherCE.theorem_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:09.213623+00:00
-- url     : https://prove2.me/theorems/60f42c3d-02d0-5bd6-b9de-b577f073acf4
-- title:
--   Theorem 9 (Existence of CE) — under Assumptions 2 and 3 a competitive equilibrium exists (corrected: strict quasiconcavity for x ≠ y)
-- statement:
--   Let a labor market with general utilities and disutilities satisfy the standing assumptions and Assumptions 2 and 3. Then it has a competitive equilibrium $(p,x,y)$.
--
--   Differences from the source:
--   - generalization: Definitions 3–4 and continuity for functions on ℝ^k (p. 21) → required only on ℝ^k_+ (`orthant k`): StronglyIncreasing, LocallyNonSatiated, ContinuousOn on the orthant, quasi(con)cavity on the orthant; reason: every bundle an agent consumes lies in ℝ^k_+ and the CE and Pareto conditions only evaluate u, d there; a function with the printed property on ℝ^k has it on ℝ^k_+, so the Lean statement specializes to the printed one
--   - correction: strictly quasiconcave: f(λx+(1−λ)y) > min{f(x), f(y)} for any x, y ∈ S, λ ∈ (0,1) (Definition 5, p. 21) → the same inequality for x ≠ y; reason: as printed, x = y forces f(x) > f(x), so no function is strictly quasiconcave and Assumption 2 would be unsatisfiable (the statement vacuous); x ≠ y is the standard definition the proof of Theorem 9 uses (p. 25). Excluded cases: none (only the impossible x = y instance is removed)
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Theorem 9, p. 23

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_ef.hex_0c.Def_LaborFisherCE_Preferences

/-!
# Theorem 9 (Existence of CE)

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Theorem 9, p. 23 (proof pp. 23–25).

**Formalization Note.**
* General (dis)utilities under Assumptions 2 (p. 21) and 3 (p. 23), with Definitions 3–5 on
  `ℝ^k_+` and strict quasiconcavity for `x ≠ y`. Strict quasiconcavity is kept (the proof uses it
  on p. 25).
* Hypotheses also include the standing assumptions (`n, m, k ≥ 1`, `B_i, E_j > 0`,
  `Σ B = Σ E`; pp. 8–9).
-/

namespace LaborFisherCE

/-- **Theorem 9 (Existence of CE)** (arXiv:2606.15060v1, p. 23): under Assumptions 2 and 3 the
labor market has a competitive equilibrium. -/
theorem theorem_9 {n m k : ℕ} (M : Market n m k) (hM : M.Standing) (hA2 : M.Assumption2)
    (hA3 : M.Assumption3) :
    ∃ (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ), M.IsCE p x y := by sorry

end LaborFisherCE
