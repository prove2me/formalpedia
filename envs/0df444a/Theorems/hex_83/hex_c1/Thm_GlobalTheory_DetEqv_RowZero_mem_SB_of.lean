-- Prove2me | Theorems.hex_83.hex_c1.Thm_GlobalTheory_DetEqv_RowZero_mem_SB_of
-- name    : GlobalTheory.DetEqv.RowZero.mem_SB_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:23:41.560125+00:00
-- url     : https://prove2.me/theorems/83c1cf38-da8c-4324-8628-1e8b89495521
-- title:
--   Row Zero: mem SB of
-- statement:
--   The Row Zero construction uses the mem SB of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFunctionalLargeRankVanish.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFunctionalLargeRankVanish.lean#L12-L20

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ec.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionalLargeRankVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.RowZero

theorem GlobalTheory.DetEqv.RowZero.mem_SB_of {X : Type} [TopologicalSpace X] {f : X → ℂ} (hf : IsLocallyConstant f) {K : Set X}
    (hK : IsCompact K) (h : ∀ x, f x ≠ 0 → x ∈ K) : f ∈ SB X := by sorry
