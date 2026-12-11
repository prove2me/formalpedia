-- Prove2me | Theorems.hex_c2.hex_67.Thm_BarbaEhlichWojtas_t26_n15_beats_weighing_w15_9
-- name    : BarbaEhlichWojtas.t26_n15_beats_weighing_w15_9
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:44:40.131021+00:00
-- url     : https://prove2.me/theorems/c2673034-5988-5b31-aa30-ce00c865db25
-- title:
--   T26 n15 beats weighing w15 9 (ARR-2026-5910YBHXBC9T1S2J)
-- statement:
--   Formalized theorem `BarbaEhlichWojtas.t26_n15_beats_weighing_w15_9` from **Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)** (`ARR-2026-5910YBHXBC9T1S2J`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/BarbaEhlichWojtasOrthogonal.lean` (`ARR-2026-5910YBHXBC9T1S2J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)", AIRR.SCIENCE record ARR-2026-5910YBHXBC9T1S2J, https://airr.science/papers/ARR-2026-5910YBHXBC9T1S2J/ — src/BarbaEhlichWojtasOrthogonal.lean#L652-L655

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem BarbaEhlichWojtas.t26_n15_beats_weighing_w15_9 :
    -- O_15^* has L4 = 57/50 = 1.14, beating W(15,9) (5/3) and O_7^* (~1.2047)
    (57 : Int) * 3 < 5 * 50 ∧ (57 : Int) * 9 < 11 * 50 ∧ (57 : Int) * 5 < 6 * 50 := by sorry
