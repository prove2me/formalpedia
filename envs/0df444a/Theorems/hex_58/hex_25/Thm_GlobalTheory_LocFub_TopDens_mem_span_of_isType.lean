-- Prove2me | Theorems.hex_58.hex_25.Thm_GlobalTheory_LocFub_TopDens_mem_span_of_isType
-- name    : GlobalTheory.LocFub.TopDens.mem_span_of_isType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:21:06.920076+00:00
-- url     : https://prove2.me/theorems/5825dbfe-cab3-5a4f-8663-29af5567bf7e
-- title:
--   Top Dens: mem span of is Type
-- statement:
--   The Top Dens construction uses the mem span of is Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensMulPullHeadL.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensMulPullHeadL.lean#L23-L44

import Mathlib
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_48.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprEqZeroOfCardNe
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm GlobalTheory.LocFub
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.LocFub GlobalTheory.LocFub.TopDens

theorem GlobalTheory.LocFub.TopDens.mem_span_of_isType {n : ℕ} {η : Alt n} (h : IsType 1 1 η) :
    η ∈ Submodule.span ℂ (Set.range fun x : Fin n × Fin n => dz x.1 * dzb x.2) := by sorry
