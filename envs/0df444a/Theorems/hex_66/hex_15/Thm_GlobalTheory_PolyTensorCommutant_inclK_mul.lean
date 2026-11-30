-- Prove2me | Theorems.hex_66.hex_15.Thm_GlobalTheory_PolyTensorCommutant_inclK_mul
-- name    : GlobalTheory.PolyTensorCommutant.inclK_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:24:01.490418+00:00
-- url     : https://prove2.me/theorems/6615d6eb-0a6c-48d3-868d-04bb04847a88
-- title:
--   Poly Tensor Commutant: incl K mul
-- statement:
--   The Poly Tensor Commutant construction uses the incl K mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixAdjoinTensorUnramifiedOfCommuteSepar.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixAdjoinTensorUnramifiedOfCommuteSepar.lean#L17-L18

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

theorem GlobalTheory.PolyTensorCommutant.inclK_mul (a : K) (x : KQ p K r) : inclK p K r a * x = a • x := by sorry
