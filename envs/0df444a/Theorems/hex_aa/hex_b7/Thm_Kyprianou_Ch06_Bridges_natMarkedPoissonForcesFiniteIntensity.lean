-- Prove2me | Theorems.hex_aa.hex_b7.Thm_Kyprianou_Ch06_Bridges_natMarkedPoissonForcesFiniteIntensity
-- name    : Kyprianou.Ch06.Bridges.natMarkedPoissonForcesFiniteIntensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:53:53.835497+00:00
-- url     : https://prove2.me/theorems/aab76f8c-0ee7-5a01-90c8-b35e4bd4622a
-- title:
--   natMarkedPoissonForcesFiniteIntensity
-- statement:
--   The original Nat-valued marked-count interface forces finite total sigma-finite mark intensity. Otherwise the finite-intensity prefix counts have diverging Poisson rates yet are bounded by the finite total count, contradicting the Chapter 2 infinite-prefix theorem.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.natMarkedPoissonForcesFiniteIntensity
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : Measure E) [SigmaFinite n]
    (N : Ω → NNReal → Set E → Nat)
    (h : Kyprianou.Ch06.IsMarkedPoissonPointProcess P n N) :
    n univ < ⊤ := by
  sorry
