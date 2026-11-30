-- Prove2me | Theorems.hex_ab.hex_88.Thm_GlobalTheory_ClassFin_RatInvTensor_exists_rational_invariant_tensor
-- name    : GlobalTheory.ClassFin.RatInvTensor.exists_rational_invariant_tensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:33:55.367935+00:00
-- url     : https://prove2.me/theorems/ab88d744-36e0-555d-b237-0feacef812c2
-- title:
--   Rat Inv Tensor: exists rational invariant tensor
-- statement:
--   The Rat Inv Tensor construction uses the exists rational invariant tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRationalInvariantTensor.lean#L115-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRationalInvariantTensor.lean#L115-L140

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftTranslationReynoldsOperatorStatement
import Definitions.hex_a6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HilbertFinitenessLeftInvariantMatrixPolyStatement
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_InvariantFormEqSumInvariantTensorsStatement
import Definitions.hex_f8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemSpanRationalKroneckerInvariantsStatement
import Definitions.hex_c7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalInvariantTensor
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
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.RatInvTensor
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ClassFin.RatInvTensor.exists_rational_invariant_tensor : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → SS Γ → ∃ (m : ℕ) (d : Fin m → ℕ) (t : TIdx ι d → ℚ), (∀ g ∈ Γ, act d (fun k => ((t k : ℚ) : ℂ)) g = (fun k => ((t k : ℚ) : ℂ))) ∧ ∀ f, IsInv Γ f → ∃ P : MvPolynomial (TIdx ι d) ℂ, ∀ y : Matrix ι ι ℂ, evC f y = MvPolynomial.eval (act d (fun k => ((t k : ℚ) : ℂ)) y) P := by sorry
