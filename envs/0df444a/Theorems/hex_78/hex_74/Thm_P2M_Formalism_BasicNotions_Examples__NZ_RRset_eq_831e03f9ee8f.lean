-- Prove2me | Theorems.hex_78.hex_74.Thm_P2M_Formalism_BasicNotions_Examples__NZ_RRset_eq_831e03f9ee8f
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_RRset_eq_831e03f9ee8f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:42:11.70561+00:00
-- url     : https://prove2.me/theorems/787409a9-8384-4aa3-b6d1-e74bbb0253c1
-- title:
--   P2 M Formalism Basic Notions Examples  NZ RRset eq 831e03f9ee8f: P2 M Formalism Basic Notions Examples  NZ RRset eq 831e03f9ee8f
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ RRset eq 831e03f9ee8f construction uses the P2 M Formalism Basic Notions Examples  NZ RRset eq 831e03f9ee8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L35-L37

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (S : RowSide D EE)

theorem P2M_Formalism_BasicNotions_Examples__NZ_RRset_eq_831e03f9ee8f {μ} (he : S.eOp μ = LinearMap.id) (hi : Function.Injective (S.iota μ)) :
    S.RRset μ = S.iota μ '' (S.Mtilde μ).carrier := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«RRset_eq» := P2M_Formalism_BasicNotions_Examples__NZ_RRset_eq_831e03f9ee8f
