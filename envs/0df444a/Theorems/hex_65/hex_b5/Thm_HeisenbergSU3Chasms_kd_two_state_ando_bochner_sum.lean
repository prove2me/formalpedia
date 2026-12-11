-- Prove2me | Theorems.hex_65.hex_b5.Thm_HeisenbergSU3Chasms_kd_two_state_ando_bochner_sum
-- name    : HeisenbergSU3Chasms.kd_two_state_ando_bochner_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:00:12.530501+00:00
-- url     : https://prove2.me/theorems/65b52fca-f64c-52a0-a3c0-477731ab3b8e
-- title:
--   Kd two state ando bochner sum: Genuine finite-sum two-state Ando-Bochner aggregation over all `m = d - 1` nonzero group
-- statement:
--   Genuine finite-sum two-state Ando-Bochner aggregation over all `m = d - 1` nonzero group
--       elements (`b = 0..m-1` representing `1..d-1`, with inverse `-b` mapped to `m - 1 - b`):
--       The swap differences `N (m - 1 - b) - N b` cancel identically via `sumN_reverse`, and
--       dropping the nonnegative intermediate sums `R b >= 0` leaves
--       `B_lower - ((d + 2) / 2) * A = (1/4) sum_{b<m} R b >= 0` for EVERY `d = m + 1 >= 2`
--       and EVERY symmetric Kubo-Ando mean `theta`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.kd_two_state_ando_bochner_sum` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L316-L347

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.kd_two_state_ando_bochner_sum (m : Nat) (N R : Nat → Rat)
    (hR : ∀ b, b < m → 0 ≤ R b) :
    let d : Rat := (m : Rat) + 1
    let A : Rat := sumN m N / 2
    let swapSum : Rat := sumN m (fun b => N (m - 1 - b) - N b)
    let interSum : Rat := sumN m (fun b => R b - (d - 2) * N b)
    let B_lower : Rat := (swapSum + interSum) / 4 + d * A
    swapSum = 0 ∧
    B_lower - ((d + 2) / 2) * A = sumN m R / 4 ∧
    0 ≤ B_lower - ((d + 2) / 2) * A := by sorry
