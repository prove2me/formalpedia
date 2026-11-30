-- Prove2me | Theorems.hex_5b.hex_b3.Thm_Kyprianou_Ch05_intervalLayerCakeBoundedV1
-- name    : Kyprianou.Ch05.intervalLayerCakeBoundedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:35:31.023987+00:00
-- url     : https://prove2.me/theorems/5bb365cb-1954-465f-8b8e-d8dd09947d75
-- title:
--   Layer cake restricted to the bounded range of an increasing test
-- statement:
--   Layer cake restricted to the bounded range of an increasing test
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.intervalLayerCakeBoundedV1 (N : Measure Real) (a b : Real) (hab : a < b)
    (g : Real → Real) (hg : Measurable g)
    (hm : MonotoneOn g (Icc a b)) (hn : 0 ≤ g a)
    (hfin : N (Ioc a b) < ⊤) :
    (∫ z in Ioc a b, g z ∂N) =
      ∫ t in Ioc 0 (g b), ((N.restrict (Ioc a b)) {z | t < g z}).toReal := by sorry
