-- Prove2me | Theorems.hex_5f.hex_91.Thm_GlobalTheory_QUnits_tensorFractionRing_units_pow_surj
-- name    : GlobalTheory.QUnits.tensorFractionRing_units_pow_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:59:36.920272+00:00
-- url     : https://prove2.me/theorems/5f91eb43-a9f1-5792-b7da-50082a4f75a1
-- title:
--   QUnits: tensor Fraction Ring units pow surj
-- statement:
--   The QUnits construction uses the tensor Fraction Ring units pow surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianDirectedUnionSubalgebras.lean#L12-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianDirectedUnionSubalgebras.lean#L12-L115

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_74.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationPowSurj
import Definitions.hex_71.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIndEtaleIsDomainIsIntegrallyClosed
import Definitions.hex_2a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootOfUnitZeroDimensionalStatement
import Definitions.hex_74.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroPolynomialMemPrimeLocalization
import Definitions.hex_28.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeTensorPolynomialIsMaximalOfMemImageStatement
import Definitions.hex_68.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianDirectedUnionSubalgebras
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.QUnits

theorem GlobalTheory.QUnits.tensorFractionRing_units_pow_surj : ∀ (q : ℕ) [NeZero q] (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T], AIC T → IsUnit (q : T) → ∀ (O : Type) [CommRing O] [Algebra T O] [Algebra (Polynomial T) O] [IsScalarTower T (Polynomial T) O] [HenselianLocalRing O] [IsSepClosed (IsLocalRing.ResidueField O)], (∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι) (Si : ι → Subalgebra (Polynomial T) O), Monotone Si ∧ (∀ s : O, ∃ i, s ∈ Si i) ∧ ∀ i, ∃ (E : Type) (_ : CommRing E) (_ : Algebra (Polynomial T) E) (_ : Algebra.Etale (Polynomial T) E) (P : Ideal E) (_ : P.IsPrime), Nonempty (Localization.AtPrime P ≃ₐ[(Polynomial T)] Si i)) → ∀ (A : Type) [CommRing A] [Algebra (Polynomial T) A] [Algebra T A] [IsScalarTower T (Polynomial T) A] (π : O →ₐ[Polynomial T] A), Function.Surjective π → ∀ u : (TensorProduct T (FractionRing T) A)ˣ, ∃ v : (TensorProduct T (FractionRing T) A)ˣ, v ^ q = u := by sorry
