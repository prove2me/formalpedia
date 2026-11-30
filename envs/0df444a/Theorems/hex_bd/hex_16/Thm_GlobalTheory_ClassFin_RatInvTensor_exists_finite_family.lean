-- Prove2me | Theorems.hex_bd.hex_16.Thm_GlobalTheory_ClassFin_RatInvTensor_exists_finite_family
-- name    : GlobalTheory.ClassFin.RatInvTensor.exists_finite_family
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:36:36.769978+00:00
-- url     : https://prove2.me/theorems/bd165d35-7b7d-470e-bef2-7ae005b6e3c3
-- title:
--   Rat Inv Tensor: exists finite family
-- statement:
--   The Rat Inv Tensor construction uses the exists finite family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRationalInvariantTensor.lean#L86-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRationalInvariantTensor.lean#L86-L113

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

theorem GlobalTheory.ClassFin.RatInvTensor.exists_finite_family {Γ : Set (Matrix ι ι ℂ)} (hΓ : IsPre Γ) (hS : SS Γ) :
    ∃ S : Set (Σ n : ℕ, ((Fin n → ι) → ℚ)), S.Finite ∧ AllFixed Γ S ∧
      ∀ f, IsInv Γ f → evC f ∈ coordAlg S := by sorry
