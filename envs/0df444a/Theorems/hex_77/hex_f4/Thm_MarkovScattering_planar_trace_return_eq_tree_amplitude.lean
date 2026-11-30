-- Prove2me | Theorems.hex_77.hex_f4.Thm_MarkovScattering_planar_trace_return_eq_tree_amplitude
-- name    : MarkovScattering.planar_trace_return_eq_tree_amplitude
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:20:17.035611+00:00
-- url     : https://prove2.me/theorems/77f4cc2d-4a7e-51de-9231-58c21cf6fc21
-- title:
--   Planar scalar tree amplitudes from mean first returns
-- statement:
--   Let $n=m+2\ge4$ and let $c$ give positive real weights to each nonsingleton interval of the $m$ gap labels, including the full interval. Let $C=\mathrm{scale}(c)$ and let $y$ be an interior point of the interval slice with $\sum_a y_a=C$. Write $D=\mathrm{slack}(c,y)$ for its affine subset slacks. For the resulting word chain, let $\tau$ be the first positive return to the empty word counted in transitions of the trace retaining the empty word and maximal words. Then $\mathbb E[\tau]=1+C^{n-3}\mathcal A(D)$, where $\mathcal A(D)$ sums the products of reciprocal internal channel slacks over independently enumerated planar cubic trees.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/PlanarTrace.lean#L52-L62

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_a3.hex_92.Def_MarkovScatteringPlanar_Components
import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn
import Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn
import Definitions.hex_65.hex_11.Def_MarkovScatteringPlanar_GraphRecursion
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Definitions.hex_cb.hex_68.Def_MarkovScatteringPlanar_PlanarTrace
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle
import Definitions.hex_eb.hex_08.Def_MarkovScatteringPlanar_TraceKernel
import Definitions.hex_02.hex_fa.Def_MarkovScatteringPlanar_WordChain
import Definitions.hex_59.hex_ca.Def_MarkovScatteringPlanar_WordGeometry
import Definitions.hex_45.hex_af.Def_MarkovScatteringPlanar_WordPlanarTrees

set_option autoImplicit false

open MarkovScattering
open MarkovScattering
open WordChain WordGeometry FiniteReturn
noncomputable section
variable {m : ℕ}

theorem MarkovScattering.planar_trace_return_eq_tree_amplitude (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (hy : ∑ a, y a = scale c) (hi : InInterior c y) :
    planarReturn hm c y hc hy hi =
      1 + scale c ^ (m-1) * WordPlanarTrees.amplitude (slack c y) Finset.univ := by sorry
