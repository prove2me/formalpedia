-- Prove2me | Theorems.hex_b2.hex_6a.Thm_GlobalTheory_DetEqv_fibreSB_hasCompactSupport
-- name    : GlobalTheory.DetEqv.fibreSB_hasCompactSupport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:07.165417+00:00
-- url     : https://prove2.me/theorems/b26a7788-b646-519b-bec6-e392adbd9670
-- title:
--   Det Eqv: fibre SB has Compact Support
-- statement:
--   The Det Eqv construction uses the fibre SB has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSBEventuallySliceEq.lean#L40-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSBEventuallySliceEq.lean#L40-L55

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DetEqv
open Set Filter Topology

theorem GlobalTheory.DetEqv.fibreSB_hasCompactSupport {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [MeasurableSpace X] (m : MeasureTheory.Measure X)
    (Φ : X × Z → ℂ) (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) :
    HasCompactSupport (fun z : Z => ∫ u, Φ (u, z) ∂m) := by sorry
