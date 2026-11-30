-- Prove2me | Theorems.hex_81.hex_eb.Thm_P2M_Formalism_BasicNotions_Examples__Ur_closed_of_max_46c6a8870bed
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_closed_of_max_46c6a8870bed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:23:04.20981+00:00
-- url     : https://prove2.me/theorems/81ebed96-c914-52a1-943a-ceb7c2b57ff4
-- title:
--   P2 M Formalism Basic Notions Examples  Ur closed of max 46c6a8870bed: P2 M Formalism Basic Notions Examples  Ur closed of max 46c6a8870bed
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur closed of max 46c6a8870bed construction uses the P2 M Formalism Basic Notions Examples  Ur closed of max 46c6a8870bed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L170-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L170-L180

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

theorem P2M_Formalism_BasicNotions_Examples__Ur_closed_of_max_46c6a8870bed (hM : Maximal (fun M => Disc M π) M) : IsClosed (M : Set C) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«closed_of_max» := P2M_Formalism_BasicNotions_Examples__Ur_closed_of_max_46c6a8870bed
