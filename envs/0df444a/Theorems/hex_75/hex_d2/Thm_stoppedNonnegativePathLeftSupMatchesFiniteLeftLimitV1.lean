-- Prove2me | Theorems.hex_75.hex_d2.Thm_stoppedNonnegativePathLeftSupMatchesFiniteLeftLimitV1
-- name    : stoppedNonnegativePathLeftSupMatchesFiniteLeftLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:34:13.06249+00:00
-- url     : https://prove2.me/theorems/75d29815-29c8-5ae1-9a4b-c5aee233b918
-- title:
--   The stopped NNReal left order envelope equals its finite living left limit
-- statement:
--   For an increasing nonnegative path and a positive surviving label, if an ordinary finite left limit exists then the raw WithTop supremum over earlier stopped values is precisely that left limit.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Order.ConditionallyCompleteLattice.Basic
open Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem stoppedNonnegativePathLeftSupMatchesFiniteLeftLimitV1
    (f : NNReal → NNReal) (D : WithTop NNReal) (y s : NNReal)
    (hs : 0 < s) (hD : (s:WithTop NNReal) < D)
    (h : Tendsto f (𝓝[<] s) (𝓝 y)) (hm : Monotone f) :
    (⨆ r : NNReal, if r < s then
      (if (r:WithTop NNReal) < D then (f r:WithTop NNReal) else ⊤)
      else ⊥) = (y:WithTop NNReal) := by sorry
