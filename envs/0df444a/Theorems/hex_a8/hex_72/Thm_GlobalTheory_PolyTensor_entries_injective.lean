-- Prove2me | Theorems.hex_a8.hex_72.Thm_GlobalTheory_PolyTensor_entries_injective
-- name    : GlobalTheory.PolyTensor.entries_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:29:46.161158+00:00
-- url     : https://prove2.me/theorems/a872304c-8bf0-5cf6-b6b4-3ffb332babdd
-- title:
--   Poly Tensor: entries injective
-- statement:
--   The Poly Tensor construction uses the entries injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixAdjoinTensorUnramifiedToMatrixInjective.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixAdjoinTensorUnramifiedToMatrixInjective.lean#L18-L21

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

theorem GlobalTheory.PolyTensor.entries_injective : Function.Injective (entries p K n γ) := by sorry
