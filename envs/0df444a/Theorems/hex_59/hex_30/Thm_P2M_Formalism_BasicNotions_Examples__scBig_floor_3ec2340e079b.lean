-- Prove2me | Theorems.hex_59.hex_30.Thm_P2M_Formalism_BasicNotions_Examples__scBig_floor_3ec2340e079b
-- name    : P2M_Formalism_BasicNotions_Examples__scBig_floor_3ec2340e079b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:46:39.595799+00:00
-- url     : https://prove2.me/theorems/59301575-fab5-517d-8895-3db7c54f5a7f
-- title:
--   P2 M Formalism Basic Notions Examples  sc Big floor 3ec2340e079b: P2 M Formalism Basic Notions Examples  sc Big floor 3ec2340e079b
-- statement:
--   The P2 M Formalism Basic Notions Examples  sc Big floor 3ec2340e079b construction uses the P2 M Formalism Basic Notions Examples  sc Big floor 3ec2340e079b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/SizeData₂.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/SizeData₂.lean#L22-L29

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_cc.hex_3e.Def_P2M_Def_Formalism_LocalRingCardinality_SpanPowerMembership_SizeData__1ded82bdf0d2e4dc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions

theorem P2M_Formalism_BasicNotions_Examples__scBig_floor_3ec2340e079b (B : ℕ) : ⌊(scBig B).x ^ ((scBig B).ez / 5)⌋₊ = B + 2 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«scBig_floor» := P2M_Formalism_BasicNotions_Examples__scBig_floor_3ec2340e079b
