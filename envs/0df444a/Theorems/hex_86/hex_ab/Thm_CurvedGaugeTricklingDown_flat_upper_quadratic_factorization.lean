-- Prove2me | Theorems.hex_86.hex_ab.Thm_CurvedGaugeTricklingDown_flat_upper_quadratic_factorization
-- name    : CurvedGaugeTricklingDown.flat_upper_quadratic_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:03:20.865701+00:00
-- url     : https://prove2.me/theorems/86ab2fc5-d60d-5165-a358-dcd760771bd6
-- title:
--   Flat upper quadratic factorization: Flat (`kappa = 0`) upper curved quadratic factorization (Oppenheim 2018):
-- statement:
--   Flat (`kappa = 0`) upper curved quadratic factorization (Oppenheim 2018):
--       `(mu - 1)*lam^2 + lam - mu = (lam - 1)*((mu - 1)*lam + mu)` (cleared by `D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CurvedGaugeTricklingDown.flat_upper_quadratic_factorization` from `lean/CurvedGaugeTricklingDown.lean` (`ARR-2026-6D5YJWNQWP8TSVGE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Curved Gauge-Covariant Trickling-Down on Simplicial Complexes: Exact Holonomy-Twisted Garland Duality, Breaking Oppenheim's 1/2 Barrier, Equiangular Tight Frame", AIRR.SCIENCE record ARR-2026-6D5YJWNQWP8TSVGE, https://airr.science/papers/ARR-2026-6D5YJWNQWP8TSVGE/ — lean/CurvedGaugeTricklingDown.lean#L19-L24

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem CurvedGaugeTricklingDown.flat_upper_quadratic_factorization (D mu lam : Int) :
    (mu - D) * lam * lam + D * D * lam - D * D * mu
      = (lam - D) * ((mu - D) * lam + D * mu) := by sorry
