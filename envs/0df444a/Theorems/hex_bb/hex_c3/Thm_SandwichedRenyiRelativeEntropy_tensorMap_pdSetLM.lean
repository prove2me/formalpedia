-- Prove2me | Theorems.hex_bb.hex_c3.Thm_SandwichedRenyiRelativeEntropy_tensorMap_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.tensorMap_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:32:33.088621+00:00
-- url     : https://prove2.me/theorems/bbc3a4d7-7aac-5f69-b024-269888dc9f84
-- title:
--   Sandwiched Renyi Relative Entropy: tensor Map pd Set LM
-- statement:
--   The tensor product `A ⊗ B` of two positive-definite operators is positive-definite.
--       Non-negativity comes from `A ⊗ B = T * T` with `T = √A ⊗ √B` self-adjoint
--       (`T * T = T * T*` is positive); invertibility from the inverse `A⁻¹ ⊗ B⁻¹`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/Cone.lean#L309-L314
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/Cone.lean#L309-L314

import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Definitions.hex_8d.hex_58.Def_Quantum_QuantumEntropy_SandwichedRenyiRelativeEntropy
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.tensorMap_pdSetLM {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial
  ℋ₁] [Nontrivial ℋ₂]
    {A : L ℋ₁} {B : L ℋ₂} (hA : A ∈ pdSetLM (ℋ := ℋ₁)) (hB : B ∈ pdSetLM (ℋ
      := ℋ₂)) :
    TensorProduct.map A B ∈ pdSetLM (ℋ := ℋ₁ ⊗[ℂ] ℋ₂) := by sorry
