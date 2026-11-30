-- Prove2me | Theorems.hex_71.hex_1b.Thm_GlobalTheory_DetEqv_fibreSB_isLocallyConstant
-- name    : GlobalTheory.DetEqv.fibreSB_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:52.443482+00:00
-- url     : https://prove2.me/theorems/711b3a61-5deb-587a-a427-3064bf770503
-- title:
--   Det Eqv: fibre SB is Locally Constant
-- statement:
--   The Det Eqv construction uses the fibre SB is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSBEventuallySliceEq.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSBEventuallySliceEq.lean#L31-L38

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

theorem GlobalTheory.DetEqv.fibreSB_isLocallyConstant {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [MeasurableSpace X] (m : MeasureTheory.Measure X)
    (Φ : X × Z → ℂ) (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) :
    IsLocallyConstant (fun z : Z => ∫ u, Φ (u, z) ∂m) := by sorry
