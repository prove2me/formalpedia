-- Prove2me | Theorems.hex_b5.hex_4a.Thm_BarbaEhlichWojtas_t21_hadamard_core_sign_preservation
-- name    : BarbaEhlichWojtas.t21_hadamard_core_sign_preservation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:44:16.655458+00:00
-- url     : https://prove2.me/theorems/b54a3bbb-083a-57d3-b1f3-61e08312ed39
-- title:
--   T21 hadamard core sign preservation (ARR-2026-5910YBHXBC9T1S2J)
-- statement:
--   Formalized theorem `BarbaEhlichWojtas.t21_hadamard_core_sign_preservation` from **Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)** (`ARR-2026-5910YBHXBC9T1S2J`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/BarbaEhlichWojtasOrthogonal.lean` (`ARR-2026-5910YBHXBC9T1S2J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)", AIRR.SCIENCE record ARR-2026-5910YBHXBC9T1S2J, https://airr.science/papers/ARR-2026-5910YBHXBC9T1S2J/ — src/BarbaEhlichWojtasOrthogonal.lean#L600-L604

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem BarbaEhlichWojtas.t21_hadamard_core_sign_preservation (r : Int) (hr : r ≥ 1) :
    2 * r - 1 > 0 ∧ 2 * r * r + r - 1 > 0 := by sorry
