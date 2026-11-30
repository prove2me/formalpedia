-- Prove2me | Theorems.hex_74.hex_2f.Thm_GlobalTheory_RowCut_mem_SB_iff
-- name    : GlobalTheory.RowCut.mem_SB_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:53.099249+00:00
-- url     : https://prove2.me/theorems/742f2d1a-9c87-5e9e-b905-afea3a8a232e
-- title:
--   Row Cut: mem SB iff
-- statement:
--   The Row Cut construction uses the mem SB iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L12-L13

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Topology Matrix
noncomputable section
open GlobalTheory GlobalTheory.RowCut

theorem GlobalTheory.RowCut.mem_SB_iff {Z : Type} [TopologicalSpace Z] (f : Z → ℂ) :
    f ∈ GlobalTheory.SplitWeil.SB Z ↔ IsLocallyConstant f ∧ HasCompactSupport f := by sorry
