-- Prove2me | Theorems.hex_4e.hex_c6.Thm_KoszulWordleCore_koszul_d2_zero_grades23
-- name    : KoszulWordleCore.koszul_d2_zero_grades23
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:07:42.777984+00:00
-- url     : https://prove2.me/theorems/4ec69648-3ad9-5f61-ad43-c7096d9b9ca2
-- title:
--   Koszul d2 zero grades23: Theorem 1 (Universal Koszul Complex Differential d^2 = 0 in Grades 2 and 3):
-- statement:
--   Theorem 1 (Universal Koszul Complex Differential d^2 = 0 in Grades 2 and 3):
--       For ALL commutative ring scalars (here arbitrary a, b, c, x, y, z, w : Int):
--         (a) Grade-2 Koszul identity: d_1 (d_2 w) = a * (-b * w) + b * (a * w) = 0;
--         (b) Grade-3 Koszul identity 1: d_1 (d_2 (x, y, z)) = 0 identically;
--         (c) Grade-3 Koszul identity 2: d_2 (d_3 w) = (0, 0, 0) identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KoszulWordleCore.koszul_d2_zero_grades23` from `lean/KoszulWordleCore.lean` (`ARR-2026-0AP007VWQM9T0879`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates", AIRR.SCIENCE record ARR-2026-0AP007VWQM9T0879, https://airr.science/papers/ARR-2026-0AP007VWQM9T0879/ (DOI: 10.5281/zenodo.24648894) â€” lean/KoszulWordleCore.lean#L11-L34

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem KoszulWordleCore.koszul_d2_zero_grades23 (a b c x y z w : Int) :
    (a * (-b * w) + b * (a * w) = 0) ∧
    (a * (-b * x - c * y) + b * (a * x - c * z) + c * (a * y + b * z) = 0) ∧
    (-b * (c * w) - c * (-b * w) = 0 ∧
      a * (c * w) - c * (a * w) = 0 ∧
      a * (-b * w) + b * (a * w) = 0) := by sorry
