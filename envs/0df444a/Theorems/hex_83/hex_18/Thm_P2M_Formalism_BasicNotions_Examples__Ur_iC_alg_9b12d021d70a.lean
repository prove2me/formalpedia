-- Prove2me | Theorems.hex_83.hex_18.Thm_P2M_Formalism_BasicNotions_Examples__Ur_iC_alg_9b12d021d70a
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_iC_alg_9b12d021d70a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:17:14.701036+00:00
-- url     : https://prove2.me/theorems/83182323-0407-4ec7-a34b-a8ee9c46ddce
-- title:
--   P2 M Formalism Basic Notions Examples  Ur i C alg 9b12d021d70a: P2 M Formalism Basic Notions Examples  Ur i C alg 9b12d021d70a
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur i C alg 9b12d021d70a construction uses the P2 M Formalism Basic Notions Examples  Ur i C alg 9b12d021d70a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L68-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L68-L68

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

theorem P2M_Formalism_BasicNotions_Examples__Ur_iC_alg_9b12d021d70a (a : ball M) : iC M (algebraMap _ _ a) = a := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«iC_alg» := P2M_Formalism_BasicNotions_Examples__Ur_iC_alg_9b12d021d70a
