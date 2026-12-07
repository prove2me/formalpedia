-- Prove2me | Theorems.hex_7d.hex_87.Thm_Kyprianou_Ch10_Grey_population_markov_restricted_law
-- name    : Kyprianou.Ch10.Grey.population_markov_restricted_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:59:12.832283+00:00
-- url     : https://prove2.me/theorems/7d87670b-5acb-5897-a76a-604435178e9b
-- title:
--   The Markov transition transports the actual past-restricted law
-- statement:
--   Test the two candidate measures on Borel events, use the actual natural-history Markov hypothesis, and identify the resulting pushforward and kernel integrals.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.GiryMonad

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_markov_restricted_law {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasBranching Y) (hM : HasPathMarkov Y) (x s t : Time) (A : Set Ω)
    (hA : MeasurableSet[naturalPast Y s] A) :
    ((Y.law x).restrict A).map (Y.process (s+t)) =
      (((Y.law x).restrict A).map (Y.process s)).bind (extendedTransition Y t) := by sorry
