-- Prove2me | Theorems.hex_a3.hex_3c.Thm_CommutatorMagic_symplectic_multiplier_strict_gt_one
-- name    : CommutatorMagic.symplectic_multiplier_strict_gt_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:30:32.419191+00:00
-- url     : https://prove2.me/theorems/a33c7cd7-bcfc-51f0-a1aa-960fa96b5a78
-- title:
--   Symplectic multiplier strict gt one: Theorem 6: Universal beta = 4 Kramers-reduced symplectic multiplier ratio > 1 at every factor:
-- statement:
--   Theorem 6: Universal beta = 4 Kramers-reduced symplectic multiplier ratio > 1 at every factor:
--       2(m + 1 - k) > 2(m - k) + 1 for all k <= m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CommutatorMagic.symplectic_multiplier_strict_gt_one` from `src/lean/CommutatorMagic.lean` (`ARR-2026-40E514RJH19R4V2A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-d Polya-Schur Real-Rootedness, the Universal Kaneko-Selberg All-beta Two-Projection Law, Frozen-Crystal Jacobi Interlacing, and Exact Clifford T-Doping Magi", AIRR.SCIENCE record ARR-2026-40E514RJH19R4V2A, https://airr.science/papers/ARR-2026-40E514RJH19R4V2A/ — src/lean/CommutatorMagic.lean#L72-L76

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem CommutatorMagic.symplectic_multiplier_strict_gt_one (m k : Nat) (h : k ≤ m) :
    2 * (m + 1 - k) > 2 * (m - k) + 1 := by sorry
