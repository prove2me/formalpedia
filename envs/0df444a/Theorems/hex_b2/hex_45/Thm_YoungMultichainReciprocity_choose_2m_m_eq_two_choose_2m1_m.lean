-- Prove2me | Theorems.hex_b2.hex_45.Thm_YoungMultichainReciprocity_choose_2m_m_eq_two_choose_2m1_m
-- name    : YoungMultichainReciprocity.choose_2m_m_eq_two_choose_2m1_m
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:44:05.847367+00:00
-- url     : https://prove2.me/theorems/b24533e2-5f24-536b-a40a-eb8aac711c97
-- title:
--   Choose 2m m eq two choose 2m1 m (ARR-2026-5FS49E2Y3J95XA84)
-- statement:
--   Formalized theorem `YoungMultichainReciprocity.choose_2m_m_eq_two_choose_2m1_m` from **Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellation for Multichains in Young's Lattice** (`ARR-2026-5FS49E2Y3J95XA84`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YoungMultichainReciprocitySharp.lean` (`ARR-2026-5FS49E2Y3J95XA84`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellatio", AIRR.SCIENCE record ARR-2026-5FS49E2Y3J95XA84, https://airr.science/papers/ARR-2026-5FS49E2Y3J95XA84/ (DOI: 10.5281/zenodo.24731685) — lean/YoungMultichainReciprocitySharp.lean#L97-L108

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem YoungMultichainReciprocity.choose_2m_m_eq_two_choose_2m1_m (m : Nat) (hm : 1 ≤ m) :
    choose (2 * m) m = 2 * choose (2 * m - 1) (m - 1) := by sorry
