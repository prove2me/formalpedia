-- Prove2me | Theorems.hex_d4.hex_4f.Thm_BarbaEhlichWojtas_evalMon_mulMon
-- name    : BarbaEhlichWojtas.evalMon_mulMon
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:45:37.612037+00:00
-- url     : https://prove2.me/theorems/d44f5c63-b97b-53ba-9bc0-2e79ee88def3
-- title:
--   Eval Mon mul Mon (ARR-2026-5910YBHXBC9T1S2J)
-- statement:
--   Formalized theorem `BarbaEhlichWojtas.evalMon_mulMon` from **Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)** (`ARR-2026-5910YBHXBC9T1S2J`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/BarbaEhlichWojtasOrthogonal.lean` (`ARR-2026-5910YBHXBC9T1S2J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)", AIRR.SCIENCE record ARR-2026-5910YBHXBC9T1S2J, https://airr.science/papers/ARR-2026-5910YBHXBC9T1S2J/ — src/BarbaEhlichWojtasOrthogonal.lean#L197-L208

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem BarbaEhlichWojtas.evalMon_mulMon (env : Nat → Int) (m1 m2 : Mon) :
    evalMon env (mulMon m1 m2) = evalMon env m1 * evalMon env m2 := by sorry
