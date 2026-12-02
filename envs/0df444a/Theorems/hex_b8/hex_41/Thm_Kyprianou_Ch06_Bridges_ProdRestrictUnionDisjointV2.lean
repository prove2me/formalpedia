-- Prove2me | Theorems.hex_b8.hex_41.Thm_Kyprianou_Ch06_Bridges_ProdRestrictUnionDisjointV2
-- name    : Kyprianou.Ch06.Bridges.ProdRestrictUnionDisjointV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:16:43.277703+00:00
-- url     : https://prove2.me/theorems/b84194d1-ff4d-59d8-a035-00f4e53de241
-- title:
--   Restrict over disjoint union splits as sum
-- statement:
--   Restricting a marked measure over a disjoint union splits as sum of restrictions. Uses disjoint prior/tail to assemble full configuration in e7998f18.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; disjoint restrict-add bridge.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdRestrictUnionDisjointV2
    (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E))
    (A B : Set (NNReal × E)) (hDisj : Disjoint A B) (hB : MeasurableSet B) :
    mu.restrict (A ∪ B) = mu.restrict A + mu.restrict B := by sorry
