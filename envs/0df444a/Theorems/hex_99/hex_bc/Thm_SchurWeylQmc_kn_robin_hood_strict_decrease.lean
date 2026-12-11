-- Prove2me | Theorems.hex_99.hex_bc.Thm_SchurWeylQmc_kn_robin_hood_strict_decrease
-- name    : SchurWeylQmc.kn_robin_hood_strict_decrease
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:05:39.684583+00:00
-- url     : https://prove2.me/theorems/99bcaeb7-e281-5cea-b659-cdcac206a4f6
-- title:
--   Kn robin hood strict decrease: Discrete Robin-Hood transfer on `K_n`: moving 1 box from row `i` to row `j > i`
-- statement:
--   Discrete Robin-Hood transfer on `K_n`: moving 1 box from row `i` to row `j > i`
--       when `lam_i >= lam_j + 2` strictly decreases `2*c(lam)` by `2*(lam_i - lam_j - 1) + 2*(j - i) >= 4`,
--       proving the balanced rectangle `((q+1)^r, q^{d-r})` uniquely minimizes `c(lam)` for `l(lam) <= d`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.kn_robin_hood_strict_decrease` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L357-L367

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.kn_robin_hood_strict_decrease (li lj i j : Int) (hgap : li ≥ lj + 2) (hij : j > i) :
    (li * li - (2 * i - 1) * li + lj * lj - (2 * j - 1) * lj)
      - ((li - 1) * (li - 1) - (2 * i - 1) * (li - 1) + (lj + 1) * (lj + 1) - (2 * j - 1) * (lj + 1))
      = 2 * (li - lj - 1) + 2 * (j - i) ∧
    2 * (li - lj - 1) + 2 * (j - i) ≥ 4 := by sorry
