-- Prove2me | Theorems.hex_b1.hex_c3.Thm_HollandLeinhardt_measurableSet_subgraphClass
-- name    : HollandLeinhardt.measurableSet_subgraphClass
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:31:08.934804+00:00
-- url     : https://prove2.me/theorems/b1c37c77-b6e3-5116-bac1-debc3ad2ecc1
-- title:
--   The class of an induced subgraph is measurable
-- statement:
--   Let $X$ be a random digraph on $g$ nodes whose arc indicators $\omega \mapsto X(\omega)_{ij}$ are measurable. For every set $K$ of nodes and every isomorphism class $u$ of digraphs on $k$ nodes, the event that the subgraph induced on $K$ is in class $u$ is measurable:
--   $$\{\omega : \mathrm{class}(X(\omega)|_K) = u\} \text{ is measurable}.$$
--
--   _Role:_ lets the general theorem be applied to dyads and triads.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Census.lean#L71-L81

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem HollandLeinhardt.measurableSet_subgraphClass {k : ℕ} {X : Ω → Fin g → Fin g → Bool}
    (hX : ∀ i j, Measurable fun ω => X ω i j) (K : Finset (Fin g)) (u : IsoClass k) :
    MeasurableSet {ω | subgraphClass k X ω K = u} := by sorry
