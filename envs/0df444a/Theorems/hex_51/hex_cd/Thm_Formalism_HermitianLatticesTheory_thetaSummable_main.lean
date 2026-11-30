-- Prove2me | Theorems.hex_51.hex_cd.Thm_Formalism_HermitianLatticesTheory_thetaSummable_main
-- name    : Formalism.HermitianLatticesTheory.thetaSummable_main
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:05:23.275932+00:00
-- url     : https://prove2.me/theorems/51cd9b02-5351-4390-a7d6-a9a1fa4d97c1
-- title:
--   Hermitian Lattices Theory: theta Summable main
-- statement:
--   The Hermitian Lattices Theory construction uses the theta Summable main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianLattices/HermitianLatticesProofs/ThetaSummable.lean#L307-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianLattices/HermitianLatticesProofs/ThetaSummable.lean#L307-L384

import Mathlib
import Definitions.hex_95.hex_42.Def_Formalism_HermitianLattices_StatementTheta
import Definitions.hex_e3.hex_18.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ThetaSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (NumberField.RingOfIntegers K) V] [IsScalarTower (NumberField.RingOfIntegers K) K V]

theorem Formalism.HermitianLatticesTheory.thetaSummable_main (h : V →ₗ⋆[K] V →ₗ[K] K)
    (hpos : ∀ x : V, x ≠ 0 → 0 < Algebra.trace ℚ K (h x x))
    (L : Submodule (NumberField.RingOfIntegers K) V) [Submodule.IsLattice K L]
    (γ : V) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun x : L => Complex.exp (Real.pi * Complex.I * τ *
        ((Algebra.trace ℚ K (h (γ + x) (γ + x)) : ℚ) : ℂ))) := by sorry
