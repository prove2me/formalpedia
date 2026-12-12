-- Prove2me | Theorems.hex_cd.hex_e8.Thm_ShapiroKaramataAczelVascGeometry_muirhead_degree3_partition_lattice_sos
-- name    : ShapiroKaramataAczelVascGeometry.muirhead_degree3_partition_lattice_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:11:32.745014+00:00
-- url     : https://prove2.me/theorems/cde8923b-8562-5103-8a76-f0ca11b256a6
-- title:
--   Muirhead degree3 partition lattice sos: **Theorem 9** (`muirhead_degree3_partition_lattice_sos`):
-- statement:
--   **Theorem 9** (`muirhead_degree3_partition_lattice_sos`):
--       Exact SOS certification of the complete degree-3 Muirhead (1903) partition lattice
--       `(3,0,0) ≻ (2,1,0) ≻ (1,1,1)` for `x, y, z > 0`:
--       (i) `2*(x^3+y^3+z^3) - (x^2*y+x*y^2+y^2*z+y*z^2+z^2*x+z*x^2) = (x+y)*(x-y)^2 + (y+z)*(y-z)^2 + (z+x)*(z-x)^2 ≥ 0`;
--       (ii) `(x^2*y+x*y^2+y^2*z+y*z^2+z^2*x+z*x^2) - 6*x*y*z = x*(y-z)^2 + y*(z-x)^2 + z*(x-y)^2 ≥ 0`;
--       with exact equilateral biconditionals `x = y ∧ y = z` on both edges.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.muirhead_degree3_partition_lattice_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L361-L401

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.muirhead_degree3_partition_lattice_sos (x y z : Int) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let m300 := 2 * (x ^ 3 + y ^ 3 + z ^ 3);
    let m210 := x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2;
    let m111 := 6 * x * y * z;
    m300 - m210 = (x + y) * (x - y) ^ 2 + (y + z) * (y - z) ^ 2 + (z + x) * (z - x) ^ 2 ∧
    m210 ≤ m300 ∧
    (m300 = m210 ↔ x = y ∧ y = z) ∧
    m210 - m111 = x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 ∧
    m111 ≤ m210 ∧
    (m210 = m111 ↔ x = y ∧ y = z) := by sorry
