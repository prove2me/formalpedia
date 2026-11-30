-- Prove2me | Theorems.hex_c1.hex_43.Thm_Formalism_HermitianLatticesTheory_traceReal_main
-- name    : Formalism.HermitianLatticesTheory.traceReal_main
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:45:10.23107+00:00
-- url     : https://prove2.me/theorems/c1435e89-6aa9-4da0-bc34-6564d1a4a7b4
-- title:
--   Hermitian Lattices Theory: trace Real main
-- statement:
--   The Hermitian Lattices Theory construction uses the trace Real main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianLattices/HermitianLatticesProofs/TraceReal.lean#L100-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianLattices/HermitianLatticesProofs/TraceReal.lean#L100-L245

import Mathlib
import Definitions.hex_e3.hex_f6.Def_Formalism_HermitianLattices_DefsCS
import Definitions.hex_e3.hex_18.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ThetaSummable
import Definitions.hex_5e.hex_8d.Def_Lemmata_GeneralBFactSecondSide_Imports
import Definitions.hex_80.hex_3a.Def_Formalism_HermitianLattices_HermitianLatticesProofs_TraceReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Matrix
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
variable [Module (NumberField.RingOfIntegers K) V]
  [IsScalarTower (NumberField.RingOfIntegers K) K V]
variable [FiniteDimensional K V]

theorem Formalism.HermitianLatticesTheory.traceReal_main (h : V →ₗ⋆[K] V →ₗ[K] K) (hS : h.IsSymm)
    (hpos : ∀ x : V, x ≠ 0 → 0 < Algebra.trace ℚ K (h x x)) :
    ∃ (N : ℕ) (ι : V →+ EuclideanSpace ℝ (Fin N)),
      (∀ x y : V, inner ℝ (ι x) (ι y) = ((Algebra.trace ℚ K (h x y) : ℚ) : ℝ)) ∧
      (∀ a : K, ∃ C : ℝ, ∀ x : V, ‖ι (a • x)‖ ≤ C * ‖ι x‖) ∧
      (∀ M : Submodule (NumberField.RingOfIntegers K) V, Submodule.IsLattice K M →
        ∃ _ : DiscreteTopology (zmap ι M), IsZLattice ℝ (zmap ι M)) := by sorry
