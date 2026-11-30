-- Prove2me | Theorems.hex_a3.hex_24.Thm_P2M_Formalism_BasicNotions_Examples__Ur_norm_le_of_integral_69c3103ed369
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_norm_le_of_integral_69c3103ed369
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:21:53.717004+00:00
-- url     : https://prove2.me/theorems/a324c2d2-bccc-4f1f-a12e-f6bfcb75c1a2
-- title:
--   P2 M Formalism Basic Notions Examples  Ur norm le of integral 69c3103ed369: P2 M Formalism Basic Notions Examples  Ur norm le of integral 69c3103ed369
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur norm le of integral 69c3103ed369 construction uses the P2 M Formalism Basic Notions Examples  Ur norm le of integral 69c3103ed369 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L79-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L79-L87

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

theorem P2M_Formalism_BasicNotions_Examples__Ur_norm_le_of_integral_69c3103ed369 {x : C} (h : IsIntegral (ball M) x) : ‖x‖ ≤ 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«norm_le_of_integral» := P2M_Formalism_BasicNotions_Examples__Ur_norm_le_of_integral_69c3103ed369
