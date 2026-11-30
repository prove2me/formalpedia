-- Prove2me | Theorems.hex_63.hex_cb.Thm_P2M_Formalism_BasicNotions_Examples__Ur_isAdic_eeae974d2976
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_isAdic_eeae974d2976
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:21:45.391802+00:00
-- url     : https://prove2.me/theorems/63cb6cc7-1816-40ef-8356-c4b66ed138c9
-- title:
--   P2 M Formalism Basic Notions Examples  Ur is Adic eeae974d2976: P2 M Formalism Basic Notions Examples  Ur is Adic eeae974d2976
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur is Adic eeae974d2976 construction uses the P2 M Formalism Basic Notions Examples  Ur is Adic eeae974d2976 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L140-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L140-L152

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

theorem P2M_Formalism_BasicNotions_Examples__Ur_isAdic_eeae974d2976 : IsAdic (maximalIdeal (ball M)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«isAdic» := P2M_Formalism_BasicNotions_Examples__Ur_isAdic_eeae974d2976
