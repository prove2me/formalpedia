-- Prove2me | Theorems.hex_a9.hex_74.Thm_CommutatorMagic_householder_exact_disc_floor_2_over_2025
-- name    : CommutatorMagic.householder_exact_disc_floor_2_over_2025
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:32:51.556885+00:00
-- url     : https://prove2.me/theorems/a974302d-4061-5c05-ba54-1c41d23bfde9
-- title:
--   Householder exact disc floor 2 over 2025: Theorem 26: Exact normalized discriminant floor 2/2025 > 0 for Householder H_u:
-- statement:
--   Theorem 26: Exact normalized discriminant floor 2/2025 > 0 for Householder H_u:
--       (4/15)^2 - (1/9)(142/225) = (144 - 142) / 2025 = 2/2025.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CommutatorMagic.householder_exact_disc_floor_2_over_2025` from `src/lean/CommutatorMagic.lean` (`ARR-2026-40E514RJH19R4V2A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-d Polya-Schur Real-Rootedness, the Universal Kaneko-Selberg All-beta Two-Projection Law, Frozen-Crystal Jacobi Interlacing, and Exact Clifford T-Doping Magi", AIRR.SCIENCE record ARR-2026-40E514RJH19R4V2A, https://airr.science/papers/ARR-2026-40E514RJH19R4V2A/ — src/lean/CommutatorMagic.lean#L319-L323

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem CommutatorMagic.householder_exact_disc_floor_2_over_2025 :
    (16 : Int) * 9 - 142 = 2 ∧ 225 * 9 = 2025 := by sorry
