-- Prove2me | Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch10_LampertiRepair_original_csbp_cannot_jump_away_from_zero_left_limit
-- name    : Kyprianou.Ch10.LampertiRepair.original_csbp_cannot_jump_away_from_zero_left_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:23:26.948715+00:00
-- url     : https://prove2.me/theorems/b18fdc84-db08-5f5c-808a-7c93b7f338d7
-- title:
--   The original CSBP is zero at a time whose left limit is zero
-- statement:
--   On short rational windows the unit Laplace cumulant is bounded above and below. A zero left limit followed by a positive value forces arbitrarily small observations before an observation above one fixed positive threshold. The countable low-then-high bound sends the probability to zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.original_csbp_cannot_jump_away_from_zero_left_limit
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T) (x : Time) :
    ∀ᵐ w ∂Y.law x, ∀ t : Time, 0 < t →
      Tendsto (fun s : Time => Y.process s w) (𝓝[<] t) (𝓝 (0 : Mass)) →
      Y.process t w = 0 := by sorry
