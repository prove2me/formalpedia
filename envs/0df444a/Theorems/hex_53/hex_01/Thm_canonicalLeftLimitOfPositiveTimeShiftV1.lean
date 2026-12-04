-- Prove2me | Theorems.hex_53.hex_01.Thm_canonicalLeftLimitOfPositiveTimeShiftV1
-- name    : canonicalLeftLimitOfPositiveTimeShiftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:58:01.047384+00:00
-- url     : https://prove2.me/theorems/5301d727-4f83-55cf-a190-3bc06224c1b7
-- title:
--   Canonical left limits commute with a strictly positive shifted time
-- statement:
--   Transport the left neighborhood by the strictly increasing translation and use uniqueness of its limit.

import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem canonicalLeftLimitOfPositiveTimeShiftV1
    (X : NNReal → ℝ) (s u : NNReal) (hu : 0 < u)
    (h : Tendsto X (𝓝[<] (s+u)) (𝓝 (Function.leftLim X (s+u)))) :
    Function.leftLim (fun t => X (s+t) - X s) u =
      Function.leftLim X (s+u) - X s  := by sorry
