-- Prove2me | Theorems.hex_a6.hex_b0.Thm_GlobalTheory_IndependentInfimum_mem_iInf_of_apply
-- name    : GlobalTheory.IndependentInfimum.mem_iInf_of_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:10:06.192048+00:00
-- url     : https://prove2.me/theorems/a6b0d2fb-2abc-5025-a92c-1f44ba2ed4c9
-- title:
--   Independent Infimum: mem i Inf of apply
-- statement:
--   The Independent Infimum construction uses the mem i Inf of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIInfOfApply.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIInfOfApply.lean#L35-L38

import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_dd.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIInfOfApply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndependentInfimum
open Module

theorem GlobalTheory.IndependentInfimum.mem_iInf_of_apply {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : I → Module.End K V) (x : I → K) (v : V) (hv : ∀ i, A i v = x i • v) :
    v ∈ ⨅ i, (A i).maxGenEigenspace (x i) := by sorry
