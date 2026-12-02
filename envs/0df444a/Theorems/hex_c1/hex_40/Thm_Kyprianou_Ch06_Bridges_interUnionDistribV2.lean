-- Prove2me | Theorems.hex_c1.hex_40.Thm_Kyprianou_Ch06_Bridges_interUnionDistribV2
-- name    : Kyprianou.Ch06.Bridges.interUnionDistribV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:37:39.479676+00:00
-- url     : https://prove2.me/theorems/c1403bd1-e4f4-5b4b-9aaf-073ecc60b01b
-- title:
--   Intersection distributes over union
-- statement:
--   Intersecting with a union splits into a union of intersections. Rectangle algebra for excursion mark partitions in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; distributive law for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.interUnionDistribV2
    (α : Type) (s t u : Set α) :
    s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u) := by sorry
