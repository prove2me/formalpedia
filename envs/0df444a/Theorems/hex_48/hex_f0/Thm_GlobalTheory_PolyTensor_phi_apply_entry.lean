-- Prove2me | Theorems.hex_48.hex_f0.Thm_GlobalTheory_PolyTensor_phi_apply_entry
-- name    : GlobalTheory.PolyTensor.phi_apply_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:29:51.868526+00:00
-- url     : https://prove2.me/theorems/48f0fcf7-0e27-5bca-b1a7-0a3a7f5abec0
-- title:
--   Poly Tensor: phi apply entry
-- statement:
--   The Poly Tensor construction uses the phi apply entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixAdjoinTensorUnramifiedToMatrixInjective.lean#L39-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixAdjoinTensorUnramifiedToMatrixInjective.lean#L39-L52

import Mathlib
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Definitions.hex_66.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixAdjoinTensorUnramifiedToMatrixInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PolyTensor
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ)
  (γ : Matrix (Fin n) (Fin n) K) (r : ℕ)

theorem GlobalTheory.PolyTensor.phi_apply_entry (x : PolyAlg p K n γ ⊗[ℚ_[p]] Qr p r) (j k : Fin n) :
    phi p K n γ r x j k =
      (LinearMap.proj (j, k) ∘ₗ entries p K n γ).rTensor (Qr p r) x := by sorry
