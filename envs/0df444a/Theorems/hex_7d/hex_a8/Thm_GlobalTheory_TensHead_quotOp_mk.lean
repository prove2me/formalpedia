-- Prove2me | Theorems.hex_7d.hex_a8.Thm_GlobalTheory_TensHead_quotOp_mk
-- name    : GlobalTheory.TensHead.quotOp_mk
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:06:30.492893+00:00
-- url     : https://prove2.me/theorems/7da800f6-552b-4132-8118-1762ab50af7a
-- title:
--   Tens Head: quot Op mk
-- statement:
--   The Tens Head construction uses the quot Op mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PiTensorMaximalStableContainsFactorKernel.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PiTensorMaximalStableContainsFactorKernel.lean#L17-L22

import Mathlib
import Definitions.hex_4c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeKerOfLocalFiniteLengthToSimpleStatement
import Definitions.hex_30.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SimpleOver
import Definitions.hex_20.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqTopOfPureTensorsOfFactorGenerators
import Definitions.hex_ff.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiTensorMaximalStableContainsFactorKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.TensHead
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.TensHead.quotOp_mk (N : Submodule ℂ V) (f : Module.End ℂ V) (h : ∀ x ∈ N, f x ∈ N) (x : V) :
    quotOp N f (N.mkQ x) = N.mkQ (f x) := by sorry
