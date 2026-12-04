-- Prove2me | Theorems.hex_8b.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__NZ_RRset_gen_eda4b2e44e16
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_RRset_gen_eda4b2e44e16
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:24:34.01254+00:00
-- url     : https://prove2.me/theorems/8b799273-ec26-5b66-bb21-19c1ba5946ca
-- title:
--   P2 M Formalism Basic Notions Examples  NZ RRset gen eda4b2e44e16: P2 M Formalism Basic Notions Examples  NZ RRset gen eda4b2e44e16
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ RRset gen eda4b2e44e16 construction uses the P2 M Formalism Basic Notions Examples  NZ RRset gen eda4b2e44e16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowP.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowP.lean#L28-L34

import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)

theorem P2M_Formalism_BasicNotions_Examples__NZ_RRset_gen_eda4b2e44e16 (μ) : S.RRset μ = S.iota μ '' ((S.Mtilde μ).carrier ∩ (S.V0 μ : Set (S.Amb μ))) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«RRset_gen» := P2M_Formalism_BasicNotions_Examples__NZ_RRset_gen_eda4b2e44e16
