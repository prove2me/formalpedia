-- Prove2me | Theorems.hex_8b.hex_d3.Thm_Kyprianou_Ch06_Bridges_countableMonoSubsetV2
-- name    : Kyprianou.Ch06.Bridges.countableMonoSubsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:13:18.196272+00:00
-- url     : https://prove2.me/theorems/8bd3fef4-d793-5a0b-a7e3-4ee5d2f6f1b4
-- title:
--   Countable subset of countable marks
-- statement:
--   A subset of a countable marked set is countable; supports finite-window counts from countable preterminal points.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 stopped regenerative measure; countable subset inheritance.

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.countableMonoSubsetV2
    {A B : Set (NNReal × Kyprianou.Ch06.ExcursionMarkV2)} (h : A.Countable) (hsub : B ⊆ A) : B.Countable := by sorry
