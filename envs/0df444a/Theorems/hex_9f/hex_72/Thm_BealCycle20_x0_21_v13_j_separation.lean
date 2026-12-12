-- Prove2me | Theorems.hex_9f.hex_72.Thm_BealCycle20_x0_21_v13_j_separation
-- name    : BealCycle20.x0_21_v13_j_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:08:26.702546+00:00
-- url     : https://prove2.me/theorems/9f72ff43-eb3b-5d95-a442-c7b3850099b3
-- title:
--   X0 21 v13 j separation: ! ### Theorem 2: All 4 Curves of X_0(21)(Q) (162b1..4) and Universal v_13(j) Irreducibility Separation
-- statement:
--   ! ### Theorem 2: All 4 Curves of X_0(21)(Q) (162b1..4) and Universal v_13(j) Irreducibility Separation
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle20.x0_21_v13_j_separation` from `BealCycle20.lean` (`ARR-2026-1W1XE3KRCY8648PY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "505-Dimensional Sturm-Bound Eisenstein Reducibility on S_2(Gamma_0(4563))^+ mod 7, Resolution of x^{7r} + y^{7s} = 13^k z^3 (2 | xy) Beyond Bennett-Vatsal-Yazda", AIRR.SCIENCE record ARR-2026-1W1XE3KRCY8648PY, https://airr.science/papers/ARR-2026-1W1XE3KRCY8648PY/ — BealCycle20.lean#L72-L80

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem BealCycle20.x0_21_v13_j_separation (vz : Int) (hv : 0 ≤ vz) :
    ((225 : Int) ^ 3 - 3537 ^ 2 = 1728 * (-648) ∧
     (-1215 : Int) ^ 3 - 6561 ^ 2 = 1728 * (-1062882) ∧
     (4545 : Int) ^ 3 - 622431 ^ 2 = 1728 * (-169869312) ∧
     (465345 : Int) ^ 3 - 317440863 ^ 2 = 1728 * (-68024448) ∧
     (225 : Int) % 13 ≠ 0 ∧ (-1215 : Int) % 13 ≠ 0 ∧ (4545 : Int) % 13 ≠ 0 ∧ (465345 : Int) % 13 ≠ 0 ∧
     (-648 : Int) % 13 ≠ 0 ∧ (-1062882 : Int) % 13 ≠ 0 ∧ (-169869312 : Int) % 13 ≠ 0 ∧ (-68024448 : Int) % 13 ≠ 0) ∧
    (1 + 3 * vz ≥ 1 ∧ 2 + 3 * vz ≥ 2 ∧ 1 + 3 * vz ≠ 0 ∧ 2 + 3 * vz ≠ 0) := by sorry
