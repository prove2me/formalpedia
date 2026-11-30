-- Prove2me | Theorems.hex_5d.hex_32.Thm_NRR_FoxNeuwirthOrderComplex_RouteBFiniteAvoidance_exists_mem_avoiding_finset_of_null
-- name    : NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance.exists_mem_avoiding_finset_of_null
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:02:27.881673+00:00
-- url     : https://prove2.me/theorems/5d327c23-87df-48f4-8a05-98fef165c725
-- title:
--   Route BFinite Avoidance: exists mem avoiding finset of null
-- statement:
--   Every set of positive measure contains a point outside a finite family of
--   null bad sets.
--
--   This is the abstract selection lemma needed by Route B.  In the collar
--   application, `goodRegion` will be an open ball around the unperturbed movable
--   assignment, and `bad i` will be the positive-ray incidence set attached to one
--   mixed face and one choice of distinguished movable vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFiniteAvoidance.lean#L55-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFiniteAvoidance.lean#L55-L80

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Definitions.hex_fb.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFiniteAvoidance
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance
open MeasureTheory
variable {E ι : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

theorem NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance.exists_mem_avoiding_finset_of_null
    (μ : Measure E)
    (bad : ι → Set E)
    (indices : Finset ι)
    (goodRegion : Set E)
    (hgood : μ goodRegion ≠ 0)
    (hnull : ∀ i ∈ indices, μ (bad i) = 0) :
    ∃ x ∈ goodRegion, ∀ i ∈ indices, x ∉ bad i := by sorry
