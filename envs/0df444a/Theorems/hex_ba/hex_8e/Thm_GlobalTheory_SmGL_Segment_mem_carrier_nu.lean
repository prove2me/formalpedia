-- Prove2me | Theorems.hex_ba.hex_8e.Thm_GlobalTheory_SmGL_Segment_mem_carrier_nu
-- name    : GlobalTheory.SmGL.Segment.mem_carrier_nu
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:27:38.868812+00:00
-- url     : https://prove2.me/theorems/ba8e3d9c-7d2c-5c7f-807a-1b695f9a9ace
-- title:
--   Segment: mem carrier nu
-- statement:
--   The Segment construction uses the mem carrier nu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SegmentLinkedShift.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SegmentLinkedShift.lean#L11-L15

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

theorem GlobalTheory.SmGL.Segment.mem_carrier_nu {Δ : Segment k} {s : ℂ} {x : IrrGL k} :
    x ∈ (Δ.nu s).carrier ↔ ∃ a : ℕ, a < Δ.len ∧ Δ.first.nu (s + a) = x := by sorry
