-- Prove2me | Theorems.hex_c6.hex_f2.Thm_P2M_Formalism_BasicNotions_Examples__Ur_ext_inj_7513d5448d13
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_ext_inj_7513d5448d13
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:23:28.360082+00:00
-- url     : https://prove2.me/theorems/c6f26cd1-6ece-4498-ac4b-7818261ba3ba
-- title:
--   P2 M Formalism Basic Notions Examples  Ur ext inj 7513d5448d13: P2 M Formalism Basic Notions Examples  Ur ext inj 7513d5448d13
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur ext inj 7513d5448d13 construction uses the P2 M Formalism Basic Notions Examples  Ur ext inj 7513d5448d13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L262-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L262-L263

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

theorem P2M_Formalism_BasicNotions_Examples__Ur_ext_inj_7513d5448d13 : Function.Injective (algebraMap (ball M) (ball (ext M ζ))) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«ext_inj» := P2M_Formalism_BasicNotions_Examples__Ur_ext_inj_7513d5448d13
