-- Prove2me | Theorems.hex_cc.hex_9a.Thm_GlobalTheory_DetEqv_fibreSB_eventually_slice_eq
-- name    : GlobalTheory.DetEqv.fibreSB_eventually_slice_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:05.763238+00:00
-- url     : https://prove2.me/theorems/cc9a7144-40ac-541f-b5c8-6ea1cfa0e6e5
-- title:
--   Det Eqv: fibre SB eventually slice eq
-- statement:
--   The Det Eqv construction uses the fibre SB eventually slice eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSBEventuallySliceEq.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSBEventuallySliceEq.lean#L10-L29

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

theorem GlobalTheory.DetEqv.fibreSB_eventually_slice_eq {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (Φ : X × Z → ℂ) (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) (z₀ : Z) :
    ∀ᶠ z in 𝓝 z₀, ∀ u, Φ (u, z) = Φ (u, z₀) := by sorry
