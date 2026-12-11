-- Prove2me | Theorems.hex_57.hex_db.Thm_CondExpCurvatureJump_popa_protection_lower_bound
-- name    : CondExpCurvatureJump.popa_protection_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:26:55.188641+00:00
-- url     : https://prove2.me/theorems/57db5925-8538-55e9-bf14-2d7c12fdbc0f
-- title:
--   Popa protection lower bound: Sharp Popa Commuting-Square Protection Inequality:
-- statement:
--   Sharp Popa Commuting-Square Protection Inequality:
--       Given non-negative weights `p, q`, single-expectation curvatures `k1, k2`,
--       carré du champ expectations `g1, g2 ≥ 0`, and non-negative cross-curvature
--       `c12 ≥ 0` (guaranteed in operator order by the exact Popa identity
--       `C12(X, X) = 1/2 (E0 + E1 + E2 + id)(X_perp^* X_perp) ≥ 0`),
--       the mixture curvature is bounded below by `min(p * k1, q * k2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.popa_protection_lower_bound` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L201-L220

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.popa_protection_lower_bound (p q k1 k2 g1 g2 c12 : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hc12 : 0 ≤ c12) :
    min (p * k1) (q * k2) * (p * g1 + q * g2) ≤
      p * p * k1 * g1 + q * q * k2 * g2 + p * q * c12 := by sorry
