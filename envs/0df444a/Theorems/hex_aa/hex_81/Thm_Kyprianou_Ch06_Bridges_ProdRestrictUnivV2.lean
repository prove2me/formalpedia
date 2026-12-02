-- Prove2me | Theorems.hex_aa.hex_81.Thm_Kyprianou_Ch06_Bridges_ProdRestrictUnivV2
-- name    : Kyprianou.Ch06.Bridges.ProdRestrictUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:14:59.758158+00:00
-- url     : https://prove2.me/theorems/aa81b049-4733-5f60-b942-64c8b6565178
-- title:
--   Restricting a marked measure to univ is identity
-- statement:
--   Restricting any marked excursion configuration to univ is the identity. Companion to the empty-restriction base case for e7998f18.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; univ-restriction base case.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdRestrictUnivV2
    (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E)) :
    mu.restrict (Set.univ : Set (NNReal × E)) = mu := by sorry
