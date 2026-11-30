-- Prove2me | Theorems.hex_cd.hex_31.Thm_P2M_Formalism_BasicNotions_Examples__ND_forms1_ipC_ab89ea414b92
-- name    : P2M_Formalism_BasicNotions_Examples__ND_forms1_ipC_ab89ea414b92
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:55:22.549436+00:00
-- url     : https://prove2.me/theorems/cd31cec1-41a8-4001-9004-4e4246112cc0
-- title:
--   P2 M Formalism Basic Notions Examples  ND forms1 ip C ab89ea414b92: P2 M Formalism Basic Notions Examples  ND forms1 ip C ab89ea414b92
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND forms1 ip C ab89ea414b92 construction uses the P2 M Formalism Basic Notions Examples  ND forms1 ip C ab89ea414b92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialColumnsRamifiedTop.lean#L329-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialColumnsRamifiedTop.lean#L329-L332

import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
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
variable (T : ℕ) [hT : Fact T.Prime]
variable {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (embLL : LL →+* ℂ)
  (Pl : Rows.Places LL) (hTau : Fintype.card Tau = R0.f) (Dst : ℝ) (hD : 0 < Dst)

theorem P2M_Formalism_BasicNotions_Examples__ND_forms1_ipC_ab89ea414b92 (φ ψ : FU) :
    (forms1 Tau T embLL Pl hTau Dst hD).ipC 0 φ ψ = starRingEnd ℂ (φ () ()) * ψ () () := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«forms1_ipC» := P2M_Formalism_BasicNotions_Examples__ND_forms1_ipC_ab89ea414b92
