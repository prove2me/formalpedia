-- Prove2me | Theorems.hex_d4.hex_00.Thm_GlobalTheory_DetEqv_RowZero_isLocallyConstant_indicator
-- name    : GlobalTheory.DetEqv.RowZero.isLocallyConstant_indicator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:23:19.362053+00:00
-- url     : https://prove2.me/theorems/d400e407-3070-51d1-be6f-a31da0c5c93e
-- title:
--   Row Zero: is Locally Constant indicator
-- statement:
--   The Row Zero construction uses the is Locally Constant indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFunctionalLargeRankVanish.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFunctionalLargeRankVanish.lean#L22-L27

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

theorem GlobalTheory.DetEqv.RowZero.isLocallyConstant_indicator {X : Type} [TopologicalSpace X] {W : Set X} (hW : IsClopen W) (c : ℂ) :
    IsLocallyConstant (W.indicator fun _ => c) := by sorry
