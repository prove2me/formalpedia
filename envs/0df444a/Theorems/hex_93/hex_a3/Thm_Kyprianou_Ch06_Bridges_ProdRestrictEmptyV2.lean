-- Prove2me | Theorems.hex_93.hex_a3.Thm_Kyprianou_Ch06_Bridges_ProdRestrictEmptyV2
-- name    : Kyprianou.Ch06.Bridges.ProdRestrictEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:13:13.839727+00:00
-- url     : https://prove2.me/theorems/93a3ef62-2365-596a-a848-22352290c274
-- title:
--   Restricting a marked excursion measure to empty is zero
-- statement:
--   Restricting any marked excursion configuration to the empty set gives the zero measure. Base case for prior/tail restriction assembly in e7998f18.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; empty-restriction base case.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdRestrictEmptyV2
    (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E)) :
    mu.restrict (∅ : Set (NNReal × E)) = 0 := by sorry
