-- Prove2me | Theorems.hex_9c.hex_bd.Thm_GlobalTheory_HTRho_FilDim_mSub_map_le
-- name    : GlobalTheory.HTRho.FilDim.mSub_map_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:37.873283+00:00
-- url     : https://prove2.me/theorems/9cbdc65c-2c36-564d-8a5c-836559b8445d
-- title:
--   Fil Dim: m Sub map le
-- statement:
--   The Fil Dim construction uses the m Sub map le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoidAlgebraActionViaRingActionApply.lean#L124-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoidAlgebraActionViaRingActionApply.lean#L124-L131

import Mathlib
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_57.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoidAlgebraActionViaRingActionApply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem GlobalTheory.HTRho.FilDim.mSub_map_le (σ : O →+* Module.End k H) (χ : C →+* k) (T : Module.End k H)
    (hT : ∀ c z, T (σ (algebraMap C O c) z) = σ (algebraMap C O c) (T z)) :
    (mSub σ χ ⊤).map T ≤ mSub σ χ (LinearMap.range T) := by sorry
