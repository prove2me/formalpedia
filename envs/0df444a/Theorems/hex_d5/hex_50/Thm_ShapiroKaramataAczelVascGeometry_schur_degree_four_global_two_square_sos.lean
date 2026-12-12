-- Prove2me | Theorems.hex_d5.hex_50.Thm_ShapiroKaramataAczelVascGeometry_schur_degree_four_global_two_square_sos
-- name    : ShapiroKaramataAczelVascGeometry.schur_degree_four_global_two_square_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:12:20.110679+00:00
-- url     : https://prove2.me/theorems/d5501b2b-7b31-5cc0-b413-aecab5916727
-- title:
--   Schur degree four global two square sos: **Theorem 24** (`schur_degree_four_global_two_square_sos`):
-- statement:
--   **Theorem 24** (`schur_degree_four_global_two_square_sos`):
--       Exact global 2-square SOS identity for degree-4 Schur's polynomial valid over ALL of `Z`
--       (and `R`, including arbitrary negative arguments):
--       `4*(x^2*(x-y)*(x-z) + y^2*(y-z)*(y-x) + z^2*(z-x)*(z-y))
--        = (2*x^2 - y^2 - z^2 - x*y - x*z + 2*y*z)^2 + 3*(y - z)^2*(x - y - z)^2 ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.schur_degree_four_global_two_square_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L961-L977

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.schur_degree_four_global_two_square_sos (x y z : Int) :
    4 * (x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y))
      = (2 * x ^ 2 - y ^ 2 - z ^ 2 - x * y - x * z + 2 * y * z) ^ 2
        + 3 * (y - z) ^ 2 * (x - y - z) ^ 2 ∧
    0 ≤ x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y) := by sorry
