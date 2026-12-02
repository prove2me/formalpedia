-- Prove2me | Theorems.hex_4b.hex_77.Thm_QuantumChannel_continuousLinearMap_eq_sum_outer_product
-- name    : QuantumChannel.continuousLinearMap_eq_sum_outer_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:45:04.913258+00:00
-- url     : https://prove2.me/theorems/4b77559a-55f8-50d1-a73b-dd3dec07d3c9
-- title:
--   Quantum Channel: continuous Linear Map eq sum outer product
-- statement:
--   Reconstruction of a continuous endomorphism from an orthonormal basis.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L523-L533
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L523-L533

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u

theorem QuantumChannel.continuousLinearMap_eq_sum_outer_product
    {ℋ : Type u} [Qudit ℋ] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ℋ) (T : B ℋ) :
    T = ∑ i : ι, (outer_product (b i) (T (b i))).toContinuousLinearMap := by sorry
