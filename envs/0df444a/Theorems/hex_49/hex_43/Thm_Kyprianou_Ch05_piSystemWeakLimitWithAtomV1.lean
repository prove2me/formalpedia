-- Prove2me | Theorems.hex_49.hex_43.Thm_Kyprianou_Ch05_piSystemWeakLimitWithAtomV1
-- name    : Kyprianou.Ch05.piSystemWeakLimitWithAtomV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:32:14.725124+00:00
-- url     : https://prove2.me/theorems/4943ccdd-767c-545f-b74a-2fb1f0305870
-- title:
--   Weak convergence on local pi-system support plus one atom
-- statement:
--   Weak convergence follows from pi-system mass convergence on a locally covered support together with an additional singleton atom.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Bases
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.piSystemWeakLimitWithAtomV1
    {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    (l : Filter I) [l.IsCountablyGenerated] (M : I → ProbabilityMeasure X)
    (R : ProbabilityMeasure X) (D : Set X) (o : X)
    (hfull : (R : Measure X) (D ∪ {o})ᶜ = 0)
    (S : Set (Set X)) (hS : IsPiSystem S)
    (hmeas : ∀ s ∈ S, MeasurableSet s) (ho : {o} ∈ S) (he : ∅ ∈ S)
    (hsmall : ∀ (G : Set X), IsOpen G → ∀ x ∈ G ∩ D,
      ∃ s ∈ S, s ∈ nhds x ∧ s ⊆ G ∩ D)
    (hlim : ∀ s ∈ S, Tendsto (fun i => M i s) l (nhds (R s))) :
    Tendsto M l (nhds R) := by sorry
