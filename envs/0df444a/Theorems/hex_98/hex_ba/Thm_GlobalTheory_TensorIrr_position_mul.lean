-- Prove2me | Theorems.hex_98.hex_ba.Thm_GlobalTheory_TensorIrr_position_mul
-- name    : GlobalTheory.TensorIrr.position_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:55:17.279871+00:00
-- url     : https://prove2.me/theorems/98ba4a81-ebda-5922-992e-0303734168de
-- title:
--   Tensor Irr: position mul
-- statement:
--   The Tensor Irr construction uses the position mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta.lean#L20-L22

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurAndTensorSubmodule
import Definitions.hex_09.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalarOfComm
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TensorIrr
open GlobalTheory.Chain.IoLift
variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, AddCommGroup (K i)] [∀ i, Module ℂ (K i)]

theorem GlobalTheory.TensorIrr.position_mul (i : ι) (f g : Module.End ℂ (K i)) : intersection_update_fsHerm_neg_one i (f * g) = intersection_update_fsHerm_neg_one i f ∘ₗ intersection_update_fsHerm_neg_one i g := by sorry
