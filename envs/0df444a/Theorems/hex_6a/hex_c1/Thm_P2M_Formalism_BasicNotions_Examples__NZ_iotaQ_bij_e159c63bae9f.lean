-- Prove2me | Theorems.hex_6a.hex_c1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_bij_e159c63bae9f
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_bij_e159c63bae9f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:16:45.570514+00:00
-- url     : https://prove2.me/theorems/6ac101b3-1cd4-598b-a1fb-8c128b872c31
-- title:
--   P2 M Formalism Basic Notions Examples  NZ iota Q bij e159c63bae9f: P2 M Formalism Basic Notions Examples  NZ iota Q bij e159c63bae9f
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ iota Q bij e159c63bae9f construction uses the P2 M Formalism Basic Notions Examples  NZ iota Q bij e159c63bae9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowG.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowG.lean#L22-L28

import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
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

theorem P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_bij_e159c63bae9f {μ} (he : S.eOp μ = LinearMap.id)
    (hiso : ∀ x y, inner ℂ (S.iota μ x) (S.iota μ y) = inner ℂ x y)
    (hs : Function.Surjective (S.iota μ)) : Function.Bijective (S.iotaQ μ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«iotaQ_bij» := P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_bij_e159c63bae9f
