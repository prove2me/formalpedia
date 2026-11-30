-- Prove2me | Theorems.hex_af.hex_ca.Thm_P2M_Formalism_BasicNotions_Examples__ND_period2_PtilCol_cf5621e4d5ba
-- name    : P2M_Formalism_BasicNotions_Examples__ND_period2_PtilCol_cf5621e4d5ba
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:58:42.396353+00:00
-- url     : https://prove2.me/theorems/afcada41-07d9-5149-aad0-84096f6de191
-- title:
--   P2 M Formalism Basic Notions Examples  ND period2 Ptil Col cf5621e4d5ba: P2 M Formalism Basic Notions Examples  ND period2 Ptil Col cf5621e4d5ba
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND period2 Ptil Col cf5621e4d5ba construction uses the P2 M Formalism Basic Notions Examples  ND period2 Ptil Col cf5621e4d5ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L29-L31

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

theorem P2M_Formalism_BasicNotions_Examples__ND_period2_PtilCol_cf5621e4d5ba (z F : ℂ) : (period2 Tau).PtilCol (fun _ _ => z) F = z * F := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«period2_PtilCol» := P2M_Formalism_BasicNotions_Examples__ND_period2_PtilCol_cf5621e4d5ba
