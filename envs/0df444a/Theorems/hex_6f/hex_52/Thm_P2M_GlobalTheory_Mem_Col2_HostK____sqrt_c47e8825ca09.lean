-- Prove2me | Theorems.hex_6f.hex_52.Thm_P2M_GlobalTheory_Mem_Col2_HostK____sqrt_c47e8825ca09
-- name    : P2M_GlobalTheory_Mem_Col2_HostK____sqrt_c47e8825ca09
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:03.939406+00:00
-- url     : https://prove2.me/theorems/6f52266a-e127-51ae-8c9c-841988729e53
-- title:
--   P2 M Global Theory Mem Col2 Host K    sqrt c47e8825ca09: P2 M Global Theory Mem Col2 Host K    sqrt c47e8825ca09
-- statement:
--   The P2 M Global Theory Mem Col2 Host K    sqrt c47e8825ca09 construction uses the P2 M Global Theory Mem Col2 Host K    sqrt c47e8825ca09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIntegralHalf.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIntegralHalf.lean#L20-L20

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_ce.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordsOfMemAdjoin
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HostK
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.UnusedSlot33.HK
open scoped BigOperators
variable {R : Ranks} (H : Host R)

theorem P2M_GlobalTheory_Mem_Col2_HostK____sqrt_c47e8825ca09 : H.φ₀ H.sqrtMinusD = Complex.I * (Real.sqrt H.d : ℂ) := by sorry

alias «GlobalTheory».«Mem».«Col2».«HostK».«φ₀_sqrt» := P2M_GlobalTheory_Mem_Col2_HostK____sqrt_c47e8825ca09
