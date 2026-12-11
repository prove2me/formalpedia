-- Prove2me | Theorems.hex_d1.hex_59.Thm_BarbaEhlichWojtas_poly_close
-- name    : BarbaEhlichWojtas.poly_close
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:46:30.232121+00:00
-- url     : https://prove2.me/theorems/d1595020-37fb-59c9-b9c7-f7eca98a87f8
-- title:
--   Poly close (ARR-2026-5910YBHXBC9T1S2J)
-- statement:
--   Formalized theorem `BarbaEhlichWojtas.poly_close` from **Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)** (`ARR-2026-5910YBHXBC9T1S2J`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/BarbaEhlichWojtasOrthogonal.lean` (`ARR-2026-5910YBHXBC9T1S2J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)", AIRR.SCIENCE record ARR-2026-5910YBHXBC9T1S2J, https://airr.science/papers/ARR-2026-5910YBHXBC9T1S2J/ — src/BarbaEhlichWojtasOrthogonal.lean#L333-L338

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem BarbaEhlichWojtas.poly_close (x0 x1 x2 x3 : Int) (e1 e2 : PExpr)
    {a b : Int}
    (ha : a = e1.eval (mkEnv x0 x1 x2 x3))
    (hb : b = e2.eval (mkEnv x0 x1 x2 x3))
    (h : toPoly e1 = toPoly e2) : a = b := by sorry
