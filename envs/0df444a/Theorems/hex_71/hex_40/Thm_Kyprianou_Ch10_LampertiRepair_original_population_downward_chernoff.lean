-- Prove2me | Theorems.hex_71.hex_40.Thm_Kyprianou_Ch10_LampertiRepair_original_population_downward_chernoff
-- name    : Kyprianou.Ch10.LampertiRepair.original_population_downward_chernoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:22:58.949687+00:00
-- url     : https://prove2.me/theorems/714065dd-f307-517b-834b-600280ec0c53
-- title:
--   An actual downward population gap has the conditional Laplace bound
-- statement:
--   The Markov law on the actual earlier history and the exponential-affine population transform bound a single finite downward gap. An infinite earlier state cannot contribute.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.original_population_downward_chernoff
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ)
    (hLap : ∀ (x t q : Time), laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (x s h q a b : Time) :
    Y.law x ({w | (a : Mass) ≤ Y.process s w} ∩ {w | Y.process (s+h) w ≤ (b : Mass)}) ≤
      ENNReal.ofReal (Real.exp ((q : ℝ)*(b : ℝ) - ((u h q).toNNReal : ℝ)*(a : ℝ))) := by sorry
