-- Prove2me | Theorems.hex_c6.hex_56.Thm_P2M_Formalism_BasicNotions_Examples__Ur_isComplete_6753c92384f1
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_isComplete_6753c92384f1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:23:12.172323+00:00
-- url     : https://prove2.me/theorems/c6560c05-a60e-569f-be22-a963a6253bf3
-- title:
--   P2 M Formalism Basic Notions Examples  Ur is Complete 6753c92384f1: P2 M Formalism Basic Notions Examples  Ur is Complete 6753c92384f1
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur is Complete 6753c92384f1 construction uses the P2 M Formalism Basic Notions Examples  Ur is Complete 6753c92384f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L158-L161

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
include hπ h0 h1 hD

theorem P2M_Formalism_BasicNotions_Examples__Ur_isComplete_6753c92384f1 [CompleteSpace C] (hc : IsClosed (M : Set C)) :
    IsAdicComplete (maximalIdeal (ball M)) (ball M) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«isComplete» := P2M_Formalism_BasicNotions_Examples__Ur_isComplete_6753c92384f1
