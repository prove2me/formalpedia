-- Prove2me | Theorems.hex_81.hex_6f.Thm_GlobalTheory_PolyTensorCommutant_bQ_apply
-- name    : GlobalTheory.PolyTensorCommutant.bQ_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:10:57.307241+00:00
-- url     : https://prove2.me/theorems/816ff9cd-29a7-5ac8-9eb5-5ab0a56f923a
-- title:
--   Poly Tensor Commutant: b Q apply
-- statement:
--   The Poly Tensor Commutant construction uses the b Q apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixAdjoinTensorUnramifiedOfCommuteSepar.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixAdjoinTensorUnramifiedOfCommuteSepar.lean#L23-L24

import Mathlib
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Definitions.hex_cc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqAevalOfCommute
import Definitions.hex_0b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixAdjoinTensorUnramifiedOfCommuteSepar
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
open GlobalTheory GlobalTheory.PolyTensorCommutant
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)
attribute [local instance] algK

theorem GlobalTheory.PolyTensorCommutant.bQ_apply (i) : bQ p K r i = inclQ p K r (Module.Basis.ofVectorSpace ℚ_[p] (Qr p r) i) := by sorry
