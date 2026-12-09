-- Prove2me | Theorems.hex_5d.hex_fb.Thm_EvenKPathQuadratic_thm3_p4_factored_quadratics_universal
-- name    : EvenKPathQuadratic.thm3_p4_factored_quadratics_universal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:23:59.831987+00:00
-- url     : https://prove2.me/theorems/5dfb3b69-0d48-52ce-83a7-a7b5d1ba7725
-- title:
--   Thm3 p4 factored quadratics universal: Exact algebraic factorization of the nine nonzero quadratic polynomials `c0 + c1*s + c2*s^2`
-- statement:
--   Exact algebraic factorization of the nine nonzero quadratic polynomials `c0 + c1*s + c2*s^2`
--   extracted from `E_{n_0}^(4)` (`n_0 = 8, 12..19`) into Theorem 3's factored forms for ALL `s : Int`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EvenKPathQuadratic.thm3_p4_factored_quadratics_universal` from `src/lean/EvenKPathQuadraticCore.lean` (`ARR-2026-16T6MY70D68G3A3S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Even-k Secular Rank-2 Schur Reduction, Affine-Quadratic Determinant Law for All Even k-Paths D(P_n^k), Complete Factored Period-12 Classification of D", AIRR.SCIENCE record ARR-2026-16T6MY70D68G3A3S, https://airr.science/papers/ARR-2026-16T6MY70D68G3A3S/ â€” src/lean/EvenKPathQuadraticCore.lean#L140-L180

import Definitions.hex_bf.hex_db.Def_EvenKPathQuadraticCore_8G3A3S

open EvenKPathQuadratic

theorem EvenKPathQuadratic.thm3_p4_factored_quadratics_universal (s : Int) :
    (-3 - 6 * s - 3 * s * s = -3 * (s + 1) * (s + 1)) ∧
    (8 + 14 * s + 6 * s * s = 2 * (s + 1) * (3 * s + 4)) ∧
    (-16 - 24 * s - 9 * s * s = -(3 * s + 4) * (3 * s + 4)) ∧
    (24 + 34 * s + 12 * s * s = 2 * (3 * s + 4) * (2 * s + 3)) ∧
    (-27 - 36 * s - 12 * s * s = -3 * (2 * s + 3) * (2 * s + 3)) ∧
    (30 + 38 * s + 12 * s * s = 2 * (3 * s + 5) * (2 * s + 3)) ∧
    (-25 - 30 * s - 9 * s * s = -(3 * s + 5) * (3 * s + 5)) ∧
    (20 + 22 * s + 6 * s * s = 2 * (3 * s + 5) * (s + 2)) := by sorry
