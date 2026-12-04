-- Prove2me | Theorems.hex_b6.hex_47.Thm_GlobalTheory_HTRho_FilDim_jSub_mono
-- name    : GlobalTheory.HTRho.FilDim.jSub_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:32.396682+00:00
-- url     : https://prove2.me/theorems/b6479bb2-d2d9-570a-91aa-d8d85dbf615f
-- title:
--   Fil Dim: j Sub mono
-- statement:
--   The Fil Dim construction uses the j Sub mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoidAlgebraActionViaRingActionApply.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoidAlgebraActionViaRingActionApply.lean#L29-L33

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

theorem GlobalTheory.HTRho.FilDim.jSub_mono {ι : Type*} (σ : O →+* Module.End k H) (χ : ι → C →+* k) {X Y : Submodule k H}
    (h : X ≤ Y) : jSub σ χ X ≤ jSub σ χ Y := by sorry
