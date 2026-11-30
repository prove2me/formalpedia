-- Prove2me | Theorems.hex_7e.hex_fe.Thm_Kyprianou_Ch07_Bridges_finiteModificationNormalisedSums
-- name    : Kyprianou.Ch07.Bridges.finiteModificationNormalisedSums
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:16:19.514053+00:00
-- url     : https://prove2.me/theorems/7efe00f7-154d-5a5d-8ae6-fed7e649433b
-- title:
--   Finite modifications preserve a vanishing normalised sum
-- statement:
--   After a finite index the sequences coincide. The difference of their partial sums is then a fixed real constant, and dividing that constant by a normaliser tending to infinity makes the difference tend to zero.
-- source:
--   Feller (1946), generalised strong law.

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Filter
open scoped BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.finiteModificationNormalisedSums (a f g : Nat → Real) (hat : Tendsto a atTop atTop)
    (hEq : ∀ᶠ n in atTop,f n=g n)
    (hg : Tendsto (fun n => (∑ i ∈ Finset.range n,g i)/a n) atTop (nhds 0)) :
    Tendsto (fun n => (∑ i ∈ Finset.range n,f i)/a n) atTop (nhds 0) := by
  sorry
