-- Prove2me | Theorems.hex_63.hex_73.Thm_HaarUnitaryL_twirl_eq_smul_one
-- name    : HaarUnitaryL.twirl_eq_smul_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:56:47.780017+00:00
-- url     : https://prove2.me/theorems/63734c37-df3e-51ec-a764-798d6e22f017
-- title:
--   Haar Unitary L: twirl eq smul one
-- statement:
--   The Haar average of a linear map is its trace divided by the dimension times the identity.
--
--   The proof unfolds the transported average and applies the scalar-identity formula
--   for the Haar integral, whose scalar is determined by trace preservation.
--   Source: arXiv:1306.5358v3, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarTwirl.lean#L175-L179
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarTwirl.lean#L175-L179

import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
set_option autoImplicit true
open QuantumState MeasureTheory TensorCFC
open HaarUnitaryCLM
open scoped TensorProduct
open HaarUnitaryL
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem HaarUnitaryL.twirl_eq_smul_one (X : L ℋ) :
    twirl X = ((Module.finrank ℂ ℋ : ℂ)⁻¹ * Tr X) • (1 : L ℋ) := by sorry
