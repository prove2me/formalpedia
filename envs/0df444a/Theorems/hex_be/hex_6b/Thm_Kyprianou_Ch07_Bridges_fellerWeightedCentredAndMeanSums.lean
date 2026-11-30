-- Prove2me | Theorems.hex_be.hex_6b.Thm_Kyprianou_Ch07_Bridges_fellerWeightedCentredAndMeanSums
-- name    : Kyprianou.Ch07.Bridges.fellerWeightedCentredAndMeanSums
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:16:19.67517+00:00
-- url     : https://prove2.me/theorems/be6be64d-a82c-5c8c-a16e-b8e07f6750b7
-- title:
--   Kronecker and Cesàro combination for Feller's norming
-- statement:
--   Apply Kronecker's lemma to the centred sequence. The nonnegative mean contribution is bounded by the Cesàro average of (i+1)c_i using monotonicity of a_i/(i+1). Both terms tend to zero.
-- source:
--   Feller (1946), generalised strong law.

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Filter
open scoped BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.fellerWeightedCentredAndMeanSums (a c d : Nat → Real) (ha : ∀ n,0 < a n)
    (hMono : Monotone a) (hr : Monotone (fun n => a n/((n:Real)+1)))
    (hat : Tendsto a atTop atTop) (hc : ∀ n,0 ≤ c n)
    (hcLim : Tendsto (fun n : Nat => ((n:Real)+1)*c n) atTop (nhds 0))
    (hd : ∃ L : Real,Tendsto (fun N => ∑ n ∈ Finset.range N,d n) atTop (nhds L)) :
    Tendsto (fun n => (∑ i ∈ Finset.range n,a i*(d i+c i))/a n) atTop (nhds 0) := by
  sorry
