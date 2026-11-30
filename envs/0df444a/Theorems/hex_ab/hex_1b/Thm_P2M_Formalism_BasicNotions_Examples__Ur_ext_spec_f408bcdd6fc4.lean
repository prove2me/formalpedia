-- Prove2me | Theorems.hex_ab.hex_1b.Thm_P2M_Formalism_BasicNotions_Examples__Ur_ext_spec_f408bcdd6fc4
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_ext_spec_f408bcdd6fc4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:23:52.928963+00:00
-- url     : https://prove2.me/theorems/ab1b68ac-ad39-427e-98ad-15c8445e628a
-- title:
--   P2 M Formalism Basic Notions Examples  Ur ext spec f408bcdd6fc4: P2 M Formalism Basic Notions Examples  Ur ext spec f408bcdd6fc4
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur ext spec f408bcdd6fc4 construction uses the P2 M Formalism Basic Notions Examples  Ur ext spec f408bcdd6fc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L270-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L270-L300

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
variable (M) (ζ : C)
variable {M}
include hπ h0 h1 hD

theorem P2M_Formalism_BasicNotions_Examples__Ur_ext_spec_f408bcdd6fc4 [CompleteSpace C] [CharZero C] (hc : IsClosed (M : Set C)) (hζ : IsIntegral M ζ) :
    Module.Finite (ball M) (ball (ext M ζ)) ∧ IsDiscreteValuationRing (ball (ext M ζ)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«ext_spec» := P2M_Formalism_BasicNotions_Examples__Ur_ext_spec_f408bcdd6fc4
