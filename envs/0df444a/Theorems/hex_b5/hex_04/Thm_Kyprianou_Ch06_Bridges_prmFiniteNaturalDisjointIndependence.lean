-- Prove2me | Theorems.hex_b5.hex_04.Thm_Kyprianou_Ch06_Bridges_prmFiniteNaturalDisjointIndependence
-- name    : Kyprianou.Ch06.Bridges.prmFiniteNaturalDisjointIndependence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:54:17.990684+00:00
-- url     : https://prove2.me/theorems/b5044a4a-f0f3-5b2f-89f8-0919b0a915c1
-- title:
--   prmFiniteNaturalDisjointIndependence
-- statement:
--   Disjoint Chapter 2 measure-valued count independence transports under the measurable natural-count map; finite sets retain their exact Poisson count laws.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.prmFiniteNaturalDisjointIndependence
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E)
    (R : Ω → Measure E)
    (h : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m R)
    (k : Nat) (A : Fin k → Set E)
    (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ProbabilityTheory.iIndepFun (fun i w => Nat.floor (R w (A i)).toReal) P := by
  sorry
