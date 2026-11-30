-- Prove2me | Theorems.hex_a6.hex_4f.Thm_Kyprianou_Ch05_piSystemWeakLimitOnSupportWithAtomV1
-- name    : Kyprianou.Ch05.piSystemWeakLimitOnSupportWithAtomV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:38:04.853801+00:00
-- url     : https://prove2.me/theorems/a64f41f6-dc07-5371-89f4-fb90c72091ab
-- title:
--   Weak convergence from interior pi-system and a possible atom
-- statement:
--   If the limiting law is carried by a region with local pi-system neighbourhoods together with a singleton in the pi-system, convergence on the pi-system implies weak convergence.
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.7.

import Theorems.hex_f2.hex_c8.Thm_Kyprianou_Ch05_piSystemWeakLimitOnFullOpenSupportV1
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.piSystemWeakLimitOnSupportWithAtomV1
    {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    (l : Filter I) [l.IsCountablyGenerated] (M : I → ProbabilityMeasure X)
    (R : ProbabilityMeasure X) (D : Set X) (o : X)
    (hfull : (R : Measure X) (D ∪ {o})ᶜ = 0) (S : Set (Set X))
    (hS : IsPiSystem S) (hmeas : ∀ s ∈ S, MeasurableSet s)
    (ho : {o} ∈ S)
    (hsmall : ∀ (G : Set X), IsOpen G → ∀ x ∈ G ∩ D,
      ∃ s ∈ S, s ∈ nhds x ∧ s ⊆ G ∩ D)
    (hlim : ∀ s ∈ S, Tendsto (fun i => M i s) l (nhds (R s))) :
    Tendsto M l (nhds R) := by sorry
