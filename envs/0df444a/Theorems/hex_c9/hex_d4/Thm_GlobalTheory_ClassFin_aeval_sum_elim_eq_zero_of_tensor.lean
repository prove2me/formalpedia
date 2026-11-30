-- Prove2me | Theorems.hex_c9.hex_d4.Thm_GlobalTheory_ClassFin_aeval_sum_elim_eq_zero_of_tensor
-- name    : GlobalTheory.ClassFin.aeval_sum_elim_eq_zero_of_tensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:44:32.892199+00:00
-- url     : https://prove2.me/theorems/c9d46552-fda4-5d81-ba55-a1c3dfef5448
-- title:
--   Class Fin: aeval sum elim eq zero of tensor
-- statement:
--   The Class Fin construction uses the aeval sum elim eq zero of tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/AevalSumElimEqZeroOfMemPts.lean#L21-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/AevalSumElimEqZeroOfMemPts.lean#L21-L89

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatComponentMemRatPolysVanishingOnMatrixSetStatement
import Definitions.hex_04.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfContractions
import Definitions.hex_03.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AevalSumElimEqZeroOfMemPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.aeval_sum_elim_eq_zero_of_tensor {ι : Type} [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ))
    (hΓ : ∀ σ : ℂ ≃+* ℂ, ∀ g ∈ Γ, g.map σ ∈ Γ)
    (t : MvPolynomial (ι × ι) ℚ ⊗[ℚ] MvPolynomial (ι × ι) ℚ)
    (ht : ∀ g ∈ Γ, ∀ h ∈ Γ, Algebra.TensorProduct.productMap
      (MvPolynomial.aeval (fun ij : ι × ι => g ij.1 ij.2))
      (MvPolynomial.aeval (fun ij : ι × ι => h ij.1 ij.2)) t = (0 : ℂ))
    (R : Type) [CommRing R] [Algebra ℚ R] (x : Matrix ι ι R) (hx : x ∈ pts Γ R)
    (y : Matrix ι ι R) (hy : y ∈ pts Γ R) :
    Algebra.TensorProduct.productMap
      (MvPolynomial.aeval (fun ij : ι × ι => x ij.1 ij.2))
      (MvPolynomial.aeval (fun ij : ι × ι => y ij.1 ij.2)) t = (0 : R) := by sorry
