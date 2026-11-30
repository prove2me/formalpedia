-- Prove2me | Theorems.hex_a6.hex_bd.Thm_GlobalTheory_PsType_apply_eq_one_of_triv_one_unit
-- name    : GlobalTheory.PsType.apply_eq_one_of_triv_one_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:24:13.470054+00:00
-- url     : https://prove2.me/theorems/a6bde7df-e426-52ef-a53b-e02f2b4f184f
-- title:
--   Ps Type: apply eq one of triv one unit
-- statement:
--   The Ps Type construction uses the apply eq one of triv one unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrderedCharacterFamilySplitsOrConstantOnUnits.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrderedCharacterFamilySplitsOrConstantOnUnits.lean#L8-L12

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_58.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrderedCharacterFamilySplitsOrConstantOnUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.apply_eq_one_of_triv_one_unit {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {χ : kˣ →* ℂˣ} (h : Triv χ 1) (u : kˣ) (hu : valuation k (u : k) = 1) : χ u = 1 := by sorry
