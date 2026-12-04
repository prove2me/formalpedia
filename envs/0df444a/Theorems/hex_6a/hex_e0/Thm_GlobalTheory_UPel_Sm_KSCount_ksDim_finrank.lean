-- Prove2me | Theorems.hex_6a.hex_e0.Thm_GlobalTheory_UPel_Sm_KSCount_ksDim_finrank
-- name    : GlobalTheory.UPel.Sm.KSCount.ksDim_finrank
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:34:51.144554+00:00
-- url     : https://prove2.me/theorems/6ae0daba-0f86-560f-8cf9-50a606dfce7e
-- title:
--   KSCount: ks Dim finrank
-- statement:
--   The KSCount construction uses the ks Dim finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMapEqOfKerEq.lean#L33-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMapEqOfKerEq.lean#L33-L52

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_8e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMapEqOfKerEq
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.KSCount
open Module GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
variable {k H O : Type*} [Field k] [AddCommGroup H] [Module k H] [Ring O]

theorem GlobalTheory.UPel.Sm.KSCount.ksDim_finrank [FiniteDimensional k H] (ρ : O →+* Module.End k H) (φ : LinearMap.BilinForm k H)
    (Fil Z : Submodule k H) : KSDim ρ φ Fil Z (finrank k ((ksSub ρ φ Fil Z).map (cls Fil))) := by sorry
