-- Prove2me | Theorems.hex_ad.hex_27.Thm_P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_adj_67cbf3369c74
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_adj_67cbf3369c74
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:16:48.820545+00:00
-- url     : https://prove2.me/theorems/ad276335-4eaa-5092-8c26-afe5682160b8
-- title:
--   P2 M Formalism Basic Notions Examples  NZ iota Q adj 67cbf3369c74: P2 M Formalism Basic Notions Examples  NZ iota Q adj 67cbf3369c74
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ iota Q adj 67cbf3369c74 construction uses the P2 M Formalism Basic Notions Examples  NZ iota Q adj 67cbf3369c74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowG.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowG.lean#L30-L42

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_adj_67cbf3369c74 {μ} (he : S.eOp μ = LinearMap.id)
    (hiso : ∀ x y, inner ℂ (S.iota μ x) (S.iota μ y) = inner ℂ x y)
    (hs : Function.Surjective (S.iota μ)) : S.iotaQ μ ∘ₗ LinearMap.adjoint (S.iotaQ μ) = LinearMap.id := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«iotaQ_adj» := P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_adj_67cbf3369c74
