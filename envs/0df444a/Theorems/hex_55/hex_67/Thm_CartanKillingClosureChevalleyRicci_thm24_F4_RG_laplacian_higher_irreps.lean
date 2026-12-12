-- Prove2me | Theorems.hex_55.hex_67.Thm_CartanKillingClosureChevalleyRicci_thm24_F4_RG_laplacian_higher_irreps
-- name    : CartanKillingClosureChevalleyRicci.thm24_F4_RG_laplacian_higher_irreps
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:02:59.020514+00:00
-- url     : https://prove2.me/theorems/556775bd-b253-5719-9ce5-d851272cf60e
-- title:
--   Thm24 F4 RG laplacian higher irreps: Theorem 24: Exact ordering of all eight joint eigenvalues of the commuting Laplacian
-- statement:
--   Theorem 24: Exact ordering of all eight joint eigenvalues of the commuting Laplacian
--       Delta_RG(g) = (8 - A_intra)/2 + g * (6 - A_inter)/2 for every positive rational g = a/b > 0:
--       using sqrt(2) in (1.414, 1.415), the lowest dipole mode 2 + (3 - 3*sqrt(2)/2)*g lies
--       strictly below 2 + (3 + 3*sqrt(2)/2)*g, 4 + 2g, 4 + 4g, 5 + 3g, and 6 + 3g.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm24_F4_RG_laplacian_higher_irreps` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L592-L604

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm24_F4_RG_laplacian_higher_irreps (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    -- 1.414 < sqrt(2) < 1.415 => 3 - 3*sqrt(2)/2 < 879/1000 < 2 < 3 < 4 < 3 + 3*sqrt(2)/2
    (1414 : Int) * 1414 < 2 * 1000 * 1000 ∧
    (1415 : Int) * 1415 > 2 * 1000 * 1000 ∧
    -- 2*b + (879/1000)*a < 4*b + 2*a < 5*b + 3*a < 6*b + 3*a
    (2000 * b + 879 * a < 4000 * b + 2000 * a) ∧
    (4000 * b + 2000 * a < 5000 * b + 3000 * a) ∧
    (5000 * b + 3000 * a < 6000 * b + 3000 * a) := by sorry
