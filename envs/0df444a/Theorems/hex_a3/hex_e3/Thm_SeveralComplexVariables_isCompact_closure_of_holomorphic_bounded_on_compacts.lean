-- Prove2me | Theorems.hex_a3.hex_e3.Thm_SeveralComplexVariables_isCompact_closure_of_holomorphic_bounded_on_compacts
-- name    : SeveralComplexVariables.isCompact_closure_of_holomorphic_bounded_on_compacts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:21:03.181941+00:00
-- url     : https://prove2.me/theorems/a3e3f002-c3c0-4d49-8e35-f540003a5292
-- title:
--   Several Complex Variables: is Compact closure of holomorphic bounded on compacts
-- statement:
--   **Montel's theorem.** A compact-locally bounded family of holomorphic maps into a
--   finite-dimensional complex normed space has compact closure in the compact-open topology.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Montel.lean#L72-L96
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Montel.lean#L72-L96

module
public import Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli
public import Definitions.hex_51.hex_de.Def_SeveralComplexVariables_Montel
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function Metric Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem SeveralComplexVariables.isCompact_closure_of_holomorphic_bounded_on_compacts
    [FiniteDimensional ℂ F] {U : TopologicalSpace.Opens (ι → ℂ)}
    {S : Set (HolomorphicMap U F)}
    (hb : ∀ K ⊆ (U : Set (ι → ℂ)), IsCompact K → ∃ M : ℝ,
      ∀ f ∈ S, ∀ z ∈ K, ‖openExtension U f.val z‖ ≤ M) : IsCompact (closure S) := by sorry
