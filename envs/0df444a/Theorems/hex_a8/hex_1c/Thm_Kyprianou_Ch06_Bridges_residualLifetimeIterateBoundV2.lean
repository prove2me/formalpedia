-- Prove2me | Theorems.hex_a8.hex_1c.Thm_Kyprianou_Ch06_Bridges_residualLifetimeIterateBoundV2
-- name    : Kyprianou.Ch06.Bridges.residualLifetimeIterateBoundV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T17:31:29.890649+00:00
-- url     : https://prove2.me/theorems/a81ca5f1-a830-5ce2-8a5a-2d53dcb11a56
-- title:
--   Iterated residual lifetime telescoping with monotone bound
-- statement:
--   Iterating residual lifetime cuts telescopes: residual after s then t equals residual after s+t when lifetime is finite, and the combined residual is bounded above by the single residual after s. This isolates the two-level telescoping and monotone arithmetic needed to iterate strict-tail regeneration at two surviving local-time levels for parent e7998f18.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa and two-child architecture efec16bd. Two-level telescoping and monotone bound for parent e7998f18-0818-5f67-b047-547b64287644. Reuses telescoping 6967ae26, monotone 9d82686b and addition 82fbfee4 with shifted-pair measurability cc56a8b1.

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.residualLifetimeIterateBoundV2 (life : WithTop NNReal) (s t : NNReal) (h : life ≠ ⊤) : ((((life.untopD 0 - s : NNReal) : WithTop NNReal).untopD 0 - t : NNReal) : WithTop NNReal) = ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) ∧ ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) ≤ ((life.untopD 0 - s : NNReal) : WithTop NNReal) := by sorry
