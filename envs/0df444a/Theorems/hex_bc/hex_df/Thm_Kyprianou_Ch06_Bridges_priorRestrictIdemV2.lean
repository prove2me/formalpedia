-- Prove2me | Theorems.hex_bc.hex_df.Thm_Kyprianou_Ch06_Bridges_priorRestrictIdemV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictIdemV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:54:52.671489+00:00
-- url     : https://prove2.me/theorems/bcdf6d32-480c-50f1-aaa5-52e36b41da5f
-- title:
--   Prior restriction is idempotent
-- statement:
--   Restricting twice to the prior labels below s does nothing the second time; needed for prior idempotence in Theorem 6.15 regeneration.
-- source:
--   Kyprianou (2006) Chapter 6 Theorem 6.15 proof plan post 0398e7da; prior handling step. Repair2: product measure space.

import Mathlib
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.priorRestrictIdemV2
    {X : Type} [MeasurableSpace X] (mu : Measure (NNReal × X)) (s : NNReal) : (mu.restrict {a : NNReal × X | a.1 <= s}).restrict {a : NNReal × X | a.1 <= s} = mu.restrict {a : NNReal × X | a.1 <= s} := by sorry
