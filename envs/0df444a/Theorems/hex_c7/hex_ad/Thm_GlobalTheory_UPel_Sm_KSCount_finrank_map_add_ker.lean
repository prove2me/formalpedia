-- Prove2me | Theorems.hex_c7.hex_ad.Thm_GlobalTheory_UPel_Sm_KSCount_finrank_map_add_ker
-- name    : GlobalTheory.UPel.Sm.KSCount.finrank_map_add_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:08.243039+00:00
-- url     : https://prove2.me/theorems/c7ade974-37bc-52e0-accc-e08feec31782
-- title:
--   KSCount: finrank map add ker
-- statement:
--   The KSCount construction uses the finrank map add ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMapEqOfKerEq.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMapEqOfKerEq.lean#L54-L58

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

theorem GlobalTheory.UPel.Sm.KSCount.finrank_map_add_ker {M N : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] (p : Submodule k M) (f : M →ₗ[k] N) :
    finrank k (p.map f) + finrank k (LinearMap.ker (f ∘ₗ p.subtype)) = finrank k p := by sorry
