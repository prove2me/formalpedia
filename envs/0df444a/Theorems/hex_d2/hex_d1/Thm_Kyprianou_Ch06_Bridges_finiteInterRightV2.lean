-- Prove2me | Theorems.hex_d2.hex_d1.Thm_Kyprianou_Ch06_Bridges_finiteInterRightV2
-- name    : Kyprianou.Ch06.Bridges.finiteInterRightV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:13:18.062285+00:00
-- url     : https://prove2.me/theorems/d2d13a7d-8c89-55e9-86c7-bbc36b70eded
-- title:
--   Finite set intersected stays finite
-- statement:
--   Intersecting a finite marked set stays finite; supports bounded-window finite long-mark counts.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 stopped regenerative measure; finite intersection stability.

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.finiteInterRightV2
    {A B : Set (NNReal × Kyprianou.Ch06.ExcursionMarkV2)} (h : A.Finite) : (A ∩ B).Finite := by sorry
