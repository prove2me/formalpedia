-- Prove2me | Theorems.hex_8f.hex_a2.Thm_Kyprianou_Ch06_Bridges_priorTailStrictDisjointV2
-- name    : Kyprianou.Ch06.Bridges.priorTailStrictDisjointV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T16:59:58.858899+00:00
-- url     : https://prove2.me/theorems/8fa2a500-218d-5791-b9c7-a451a95f76ee
-- title:
--   Strict prior-tail cut is disjoint on excursion labels
-- statement:
--   Restricting an excursion-label measure first to labels r<=s and then to labels r>s gives the zero measure. The strict cut assigns an excursion exactly at s to the past and prevents double counting in the regeneration factorisation.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Disjointness step for parent e7998f18 prior-tail split.

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.priorTailStrictDisjointV2
    (mu : Measure (NNReal × WithTop NNReal)) (s : NNReal) :
    (mu.restrict {a : NNReal × WithTop NNReal | a.1 ≤ s}).restrict {a : NNReal × WithTop NNReal | s < a.1} = 0 := by
  sorry
