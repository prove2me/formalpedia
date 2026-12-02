-- Prove2me | Theorems.hex_5b.hex_c0.Thm_HaarUnitaryL_twirlRight_eq
-- name    : HaarUnitaryL.twirlRight_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:56:47.796146+00:00
-- url     : https://prove2.me/theorems/5bc079f7-d3c6-59f4-8e76-29f296c72fef
-- title:
--   Haar Unitary L: twirl Right eq
-- statement:
--   The second-factor Haar average is the right partial trace tensored with the mixed state.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarTwirl.lean#L573-L579
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarTwirl.lean#L573-L579

import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
set_option autoImplicit true
open QuantumState MeasureTheory TensorCFC
open HaarUnitaryCLM
open scoped TensorProduct
open HaarUnitaryL
universe u
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₂]

theorem HaarUnitaryL.twirlRight_eq (X : L (ℋ₁ ⊗[ℂ] ℋ₂)) :
    twirlRight X =
      TensorProduct.map (QuantumChannel.traceOutRight X)
        ((Module.finrank ℂ ℋ₂ : ℂ)⁻¹ • (1 : L ℋ₂)) := by sorry
