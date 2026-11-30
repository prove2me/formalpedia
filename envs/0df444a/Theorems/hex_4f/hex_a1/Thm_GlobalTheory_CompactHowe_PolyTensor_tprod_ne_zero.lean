-- Prove2me | Theorems.hex_4f.hex_a1.Thm_GlobalTheory_CompactHowe_PolyTensor_tprod_ne_zero
-- name    : GlobalTheory.CompactHowe.PolyTensor.tprod_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:53:06.480659+00:00
-- url     : https://prove2.me/theorems/4fa104d1-63e4-4b3e-a6ae-533dbdb5a9c4
-- title:
--   Poly Tensor: tprod ne zero
-- statement:
--   The Poly Tensor construction uses the tprod ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEquivariantPiTensorPolynomialBilinear.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEquivariantPiTensorPolynomialBilinear.lean#L80-L87

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivariantPiTensorPolynomialBilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompactHowe GlobalTheory.CompactHowe.PolyTensor
open MvPolynomial
variable {ι σ : Type} [Fintype ι]
variable {A B : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)]
omit [Fintype ι]

theorem GlobalTheory.CompactHowe.PolyTensor.tprod_ne_zero [Finite ι] (v : ∀ i, B i) (hv : ∀ i, v i ≠ 0) :
    PiTensorProduct.tprod ℂ v ≠ 0 := by sorry
