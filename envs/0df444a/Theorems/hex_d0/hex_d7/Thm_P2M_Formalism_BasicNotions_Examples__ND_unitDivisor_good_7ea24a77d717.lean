-- Prove2me | Theorems.hex_d0.hex_d7.Thm_P2M_Formalism_BasicNotions_Examples__ND_unitDivisor_good_7ea24a77d717
-- name    : P2M_Formalism_BasicNotions_Examples__ND_unitDivisor_good_7ea24a77d717
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:56:45.156074+00:00
-- url     : https://prove2.me/theorems/d0d7bce3-3ce6-5838-9557-280e96a5f890
-- title:
--   P2 M Formalism Basic Notions Examples  ND unit Divisor good 7ea24a77d717: P2 M Formalism Basic Notions Examples  ND unit Divisor good 7ea24a77d717
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND unit Divisor good 7ea24a77d717 construction uses the P2 M Formalism Basic Notions Examples  ND unit Divisor good 7ea24a77d717 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L160-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L160-L161

import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_0f.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (Tau : Type) [Fintype Tau]
variable (K : Type) [Field K] [NumberField K] [StarRing K]

theorem P2M_Formalism_BasicNotions_Examples__ND_unitDivisor_good_7ea24a77d717 : (div2 K).RR.Good ∧ ∀ u, ((div2 K).Nu u).Good := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«unitDivisor_good» := P2M_Formalism_BasicNotions_Examples__ND_unitDivisor_good_7ea24a77d717
