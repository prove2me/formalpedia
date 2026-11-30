-- Prove2me | Theorems.hex_9f.hex_97.Thm_P2M_Formalism_BasicNotions_Examples__Ur_iC_mem_c3593b2e6a3a
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_iC_mem_c3593b2e6a3a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:21:57.156389+00:00
-- url     : https://prove2.me/theorems/9f974bf0-3ffc-4c8b-80a2-873df5a084f5
-- title:
--   P2 M Formalism Basic Notions Examples  Ur i C mem c3593b2e6a3a: P2 M Formalism Basic Notions Examples  Ur i C mem c3593b2e6a3a
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur i C mem c3593b2e6a3a construction uses the P2 M Formalism Basic Notions Examples  Ur i C mem c3593b2e6a3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L70-L72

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

theorem P2M_Formalism_BasicNotions_Examples__Ur_iC_mem_c3593b2e6a3a (x : FractionRing (ball M)) : iC M x ∈ M := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«iC_mem» := P2M_Formalism_BasicNotions_Examples__Ur_iC_mem_c3593b2e6a3a
