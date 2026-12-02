-- Prove2me | Theorems.hex_4c.hex_8a.Thm_QuantumChannel_comp_dual_equiv_symm_eq
-- name    : QuantumChannel.comp_dual_equiv_symm_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:15.662145+00:00
-- url     : https://prove2.me/theorems/4c8a0dc2-eb6f-5bce-9178-3c561bc29493
-- title:
--   Quantum Channel: comp dual equiv symm eq
-- statement:
--   The Quantum Channel construction uses the comp dual equiv symm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L277-L294
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L277-L294

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.comp_dual_equiv_symm_eq (b : Module.Basis ι ℂ ℋ₂)
  (B : L ℋ₂) : B ∘ₗ
      (b.toDualEquiv.symm : Module.Dual ℂ ℋ₂ →ₗ[ℂ] ℋ₂)
    = ((Module.evalEquiv ℂ ℋ₂).symm :
        Module.Dual ℂ (Module.Dual ℂ ℋ₂) →ₗ[ℂ] ℋ₂) ∘ₗ
      ((l_transpose b B) ∘ₗ
        (b.toDualEquiv.symm : Module.Dual ℂ ℋ₂ →ₗ[ℂ] ℋ₂)).dualMap := by sorry
