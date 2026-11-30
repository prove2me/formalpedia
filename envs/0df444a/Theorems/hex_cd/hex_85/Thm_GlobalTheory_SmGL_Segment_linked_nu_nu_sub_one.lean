-- Prove2me | Theorems.hex_cd.hex_85.Thm_GlobalTheory_SmGL_Segment_linked_nu_nu_sub_one
-- name    : GlobalTheory.SmGL.Segment.linked_nu_nu_sub_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:27:38.629021+00:00
-- url     : https://prove2.me/theorems/cd8572b7-ea73-5a6b-a63d-0a413467e746
-- title:
--   Segment: linked nu nu sub one
-- statement:
--   The Segment construction uses the linked nu nu sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SegmentLinkedShift.lean#L17-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SegmentLinkedShift.lean#L17-L61

import Mathlib
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_b8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentLinkedShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.Segment
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SmGL.Segment.linked_nu_nu_sub_one (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (Δ : Segment k) (t : ℝ) :
    (Δ.nu (t : ℂ)).Linked (Δ.nu ((t - 1 : ℝ) : ℂ)) := by sorry
