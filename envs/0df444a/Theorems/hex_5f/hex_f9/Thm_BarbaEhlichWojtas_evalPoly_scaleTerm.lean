-- Prove2me | Theorems.hex_5f.hex_f9.Thm_BarbaEhlichWojtas_evalPoly_scaleTerm
-- name    : BarbaEhlichWojtas.evalPoly_scaleTerm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:46:06.028802+00:00
-- url     : https://prove2.me/theorems/5ff90429-d997-5943-9ef6-8490d7617749
-- title:
--   Eval Poly scale Term (ARR-2026-5910YBHXBC9T1S2J)
-- statement:
--   Formalized theorem `BarbaEhlichWojtas.evalPoly_scaleTerm` from **Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)** (`ARR-2026-5910YBHXBC9T1S2J`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/BarbaEhlichWojtasOrthogonal.lean` (`ARR-2026-5910YBHXBC9T1S2J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)", AIRR.SCIENCE record ARR-2026-5910YBHXBC9T1S2J, https://airr.science/papers/ARR-2026-5910YBHXBC9T1S2J/ — src/BarbaEhlichWojtasOrthogonal.lean#L262-L271

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem BarbaEhlichWojtas.evalPoly_scaleTerm (env : Nat → Int) (m : Mon) (c : ZPair) (q : Poly) :
    evalPoly env (scaleTerm m c q) = (zEval c * evalMon env m) * evalPoly env q := by sorry
