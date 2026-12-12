-- Prove2me | Theorems.hex_81.hex_95.Thm_ShapiroKaramataAczelVascGeometry_muirhead_degree4_partition_lattice_sos
-- name    : ShapiroKaramataAczelVascGeometry.muirhead_degree4_partition_lattice_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:11:38.628388+00:00
-- url     : https://prove2.me/theorems/8195011b-5cf7-5b68-bcc4-b5770752c87b
-- title:
--   Muirhead degree4 partition lattice sos: **Theorem 10** (`muirhead_degree4_partition_lattice_sos`):
-- statement:
--   **Theorem 10** (`muirhead_degree4_partition_lattice_sos`):
--       Exact SOS certification of all three covering relations in the degree-4 Muirhead (1903)
--       partition lattice `(4,0,0) ≻ (3,1,0) ≻ (2,2,0) ≻ (2,1,1)` for `x, y, z ≥ 0`:
--       (i) `m400 - m310 = ∑_{cyc} (x^2 + x*y + y^2)*(x - y)^2 ≥ 0`;
--       (ii) `m310 - m220 = ∑_{cyc} x*y*(x - y)^2 ≥ 0`;
--       (iii) `m220 - m211 = ∑_{cyc} x^2*(y - z)^2 ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.muirhead_degree4_partition_lattice_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L403-L443

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.muirhead_degree4_partition_lattice_sos (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let m400 := 2 * (x ^ 4 + y ^ 4 + z ^ 4);
    let m310 := x ^ 3 * y + x * y ^ 3 + y ^ 3 * z + y * z ^ 3 + z ^ 3 * x + z * x ^ 3;
    let m220 := 2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2);
    let m211 := 2 * x * y * z * (x + y + z);
    m400 - m310 = (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2 + (y ^ 2 + y * z + z ^ 2) * (y - z) ^ 2
        + (z ^ 2 + z * x + x ^ 2) * (z - x) ^ 2 ∧
    m310 ≤ m400 ∧
    m310 - m220 = x * y * (x - y) ^ 2 + y * z * (y - z) ^ 2 + z * x * (z - x) ^ 2 ∧
    m220 ≤ m310 ∧
    m220 - m211 = x ^ 2 * (y - z) ^ 2 + y ^ 2 * (z - x) ^ 2 + z ^ 2 * (x - y) ^ 2 ∧
    m211 ≤ m220 := by sorry
