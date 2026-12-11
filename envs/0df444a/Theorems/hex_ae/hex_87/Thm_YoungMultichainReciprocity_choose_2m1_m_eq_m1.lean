-- Prove2me | Theorems.hex_ae.hex_87.Thm_YoungMultichainReciprocity_choose_2m1_m_eq_m1
-- name    : YoungMultichainReciprocity.choose_2m1_m_eq_m1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:44:12.009479+00:00
-- url     : https://prove2.me/theorems/ae877239-71c1-594d-9158-ba2cd513c4c8
-- title:
--   Choose 2m1 m eq m1 (ARR-2026-5FS49E2Y3J95XA84)
-- statement:
--   Formalized theorem `YoungMultichainReciprocity.choose_2m1_m_eq_m1` from **Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellation for Multichains in Young's Lattice** (`ARR-2026-5FS49E2Y3J95XA84`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YoungMultichainReciprocitySharp.lean` (`ARR-2026-5FS49E2Y3J95XA84`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellatio", AIRR.SCIENCE record ARR-2026-5FS49E2Y3J95XA84, https://airr.science/papers/ARR-2026-5FS49E2Y3J95XA84/ (DOI: 10.5281/zenodo.24731685) — lean/YoungMultichainReciprocitySharp.lean#L110-L116

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem YoungMultichainReciprocity.choose_2m1_m_eq_m1 (m : Nat) (hm : 1 ≤ m) :
    choose (2 * m - 1) m = choose (2 * m - 1) (m - 1) := by sorry
