-- Prove2me | Theorems.hex_9e.hex_e3.Thm_HaarUnitaryL_twirlLeft_eq
-- name    : HaarUnitaryL.twirlLeft_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:56:47.689157+00:00
-- url     : https://prove2.me/theorems/9ee37622-5a32-54f6-9383-df328a68662f
-- title:
--   Haar Unitary L: twirl Left eq
-- statement:
--   Averaging the first tensor factor gives its maximally mixed operator tensored with
--   the left partial trace, for an arbitrary linear map on the tensor product.
--   Explicitly, `twirlLeft X = ((finrank ℂ ℋ₁)⁻¹ • 1) ⊗ Tr_{ℋ₁} X`, where
--   `Tr_{ℋ₁}` (`QuantumChannel.traceOutLeft`) traces out the first tensor factor.
--
--   Source: arXiv:1306.5358v3, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarTwirl.lean#L455-L461
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarTwirl.lean#L455-L461

import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
set_option autoImplicit true
open QuantumState MeasureTheory TensorCFC
open HaarUnitaryCLM
open scoped TensorProduct
open HaarUnitaryL
universe u
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₁]

theorem HaarUnitaryL.twirlLeft_eq (X : L (ℋ₁ ⊗[ℂ] ℋ₂)) :
    twirlLeft X =
      TensorProduct.map ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ • (1 : L ℋ₁))
        (QuantumChannel.traceOutLeft X) := by sorry
