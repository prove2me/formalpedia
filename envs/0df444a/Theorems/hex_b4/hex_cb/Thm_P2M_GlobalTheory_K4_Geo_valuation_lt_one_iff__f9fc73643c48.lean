-- Prove2me | Theorems.hex_b4.hex_cb.Thm_P2M_GlobalTheory_K4_Geo_valuation_lt_one_iff__f9fc73643c48
-- name    : P2M_GlobalTheory_K4_Geo_valuation_lt_one_iff__f9fc73643c48
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:29:10.343119+00:00
-- url     : https://prove2.me/theorems/b4cb4239-019e-40dc-bfd4-1b2bc4658b8d
-- title:
--   P2 M Global Theory K4 Geo valuation lt one iff  f9fc73643c48: P2 M Global Theory K4 Geo valuation lt one iff  f9fc73643c48
-- statement:
--   The P2 M Global Theory K4 Geo valuation lt one iff  f9fc73643c48 construction uses the P2 M Global Theory K4 Geo valuation lt one iff  f9fc73643c48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixingSubgroupOfIntermediateFieldProperties.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixingSubgroupOfIntermediateFieldProperties.lean#L22-L28

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixingSubgroupOfIntermediateFieldProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KCoh Polynomial
noncomputable section
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.Geo
open Topology GlobalTheory.NeedB

theorem P2M_GlobalTheory_K4_Geo_valuation_lt_one_iff__f9fc73643c48 {Ω : Type} [Field Ω] (B : ValuationSubring Ω) (y : Ω) :
    B.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ B := by sorry

alias «GlobalTheory».«K4».«Geo».«valuation_lt_one_iff'» := P2M_GlobalTheory_K4_Geo_valuation_lt_one_iff__f9fc73643c48
