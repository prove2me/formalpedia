-- Prove2me | Theorems.hex_a2.hex_aa.Thm_GlobalTheory_HTRho_FilDim_mSub_gen
-- name    : GlobalTheory.HTRho.FilDim.mSub_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:31:07.527399+00:00
-- url     : https://prove2.me/theorems/a2aa0bcd-4ac1-5887-b870-b232f28d0192
-- title:
--   Fil Dim: m Sub gen
-- statement:
--   The Fil Dim construction uses the m Sub gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoidAlgebraActionViaRingActionApply.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoidAlgebraActionViaRingActionApply.lean#L13-L15

import Mathlib
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_57.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoidAlgebraActionViaRingActionApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module GlobalTheory.HTRho
noncomputable section
open GlobalTheory GlobalTheory.HTRho GlobalTheory.HTRho.FilDim
variable {k H O C : Type*} [Field k] [AddCommGroup H] [Module k H] [Ring O] [CommRing C] [Algebra C O]

theorem GlobalTheory.HTRho.FilDim.mSub_gen (σ : O →+* Module.End k H) (χ : C →+* k) {X : Submodule k H} (c : C) {x : H}
    (hx : x ∈ X) : σ (algebraMap C O c) x - χ c • x ∈ mSub σ χ X := by sorry
