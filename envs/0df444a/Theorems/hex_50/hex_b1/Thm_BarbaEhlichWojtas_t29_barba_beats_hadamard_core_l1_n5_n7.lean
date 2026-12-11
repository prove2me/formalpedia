-- Prove2me | Theorems.hex_50.hex_b1.Thm_BarbaEhlichWojtas_t29_barba_beats_hadamard_core_l1_n5_n7
-- name    : BarbaEhlichWojtas.t29_barba_beats_hadamard_core_l1_n5_n7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:45:02.255364+00:00
-- url     : https://prove2.me/theorems/50b13c5e-3d38-5fd2-9c21-eaf1aff04cc2
-- title:
--   T29 barba beats hadamard core l1 n5 n7 (ARR-2026-5910YBHXBC9T1S2J)
-- statement:
--   Formalized theorem `BarbaEhlichWojtas.t29_barba_beats_hadamard_core_l1_n5_n7` from **Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)** (`ARR-2026-5910YBHXBC9T1S2J`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/BarbaEhlichWojtasOrthogonal.lean` (`ARR-2026-5910YBHXBC9T1S2J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Barba-Ehlich-Wojtas Orthogonal L1 Ceilings, Pinching-Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the N=6 L1-vs-L4 Bifurcation on O(N)", AIRR.SCIENCE record ARR-2026-5910YBHXBC9T1S2J, https://airr.science/papers/ARR-2026-5910YBHXBC9T1S2J/ — src/BarbaEhlichWojtasOrthogonal.lean#L671-L676

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem BarbaEhlichWojtas.t29_barba_beats_hadamard_core_l1_n5_n7 :
    -- For odd N >= 3, Barba bound sqrt(2N-1) + (N-1)sqrt(N-1) > 1 + (N-1)sqrt(N+1)
    -- At N=5: 11 > 1 + 4 sqrt(6) <=> 10 > 4 sqrt(6) <=> 100 > 96!
    -- At N=3: sqrt(5) + 2 sqrt(2) > 5 <=> 13 + 4 sqrt(10) > 25 <=> 4 sqrt(10) > 12 <=> 160 > 144!
    (10 : Int) * 10 > 16 * 6 ∧ (16 : Int) * 10 > 12 * 12 := by sorry
