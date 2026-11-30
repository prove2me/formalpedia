-- Prove2me | Theorems.hex_a6.hex_09.Thm_MarkovScattering_wordTraceReturn_eq
-- name    : MarkovScattering.wordTraceReturn_eq
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:19:35.125132+00:00
-- url     : https://prove2.me/theorems/a60974df-a003-4519-8d1a-c0177e6fd8c7
-- title:
--   The empty-word trace return is the stationary window order sum
-- statement:
--   Let $m\ge2$ be the number of gap labels and $C>0$ a real scale. Suppose the slack $D(S)$ satisfies $0<D(S)\le C$ for every nonempty proper subset $S$ of the labels. For the corresponding word chain, retain the empty word and the maximal words in the trace. The mean positive return time to the empty word in trace steps is $1+C^{m-1}F_{\mathrm{root}}(D)$, where $F_{\mathrm{root}}$ sums all complete orders, multiplying reciprocals of their nonempty proper suffix slacks.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/PlanarTrace.lean#L40-L45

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

theorem MarkovScattering.wordTraceReturn_eq (hm : 2 ≤ m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ C) :
    wordTraceReturn (by omega) D C hp hu = 1 + C ^ (m-1) * rootOrderSum D Finset.univ := by sorry
