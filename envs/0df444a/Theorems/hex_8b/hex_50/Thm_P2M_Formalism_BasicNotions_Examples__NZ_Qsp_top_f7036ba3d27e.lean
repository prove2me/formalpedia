-- Prove2me | Theorems.hex_8b.hex_50.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Qsp_top_f7036ba3d27e
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_Qsp_top_f7036ba3d27e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:05:28.985094+00:00
-- url     : https://prove2.me/theorems/8b50b674-a1cf-5c53-8843-efda5efbc1a7
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Qsp top f7036ba3d27e: P2 M Formalism Basic Notions Examples  NZ Qsp top f7036ba3d27e
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Qsp top f7036ba3d27e construction uses the P2 M Formalism Basic Notions Examples  NZ Qsp top f7036ba3d27e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L23-L24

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_Qsp_top_f7036ba3d27e {μ} (he : S.eOp μ = LinearMap.id) (hi : Function.Injective (S.iota μ)) : S.Qsp μ = ⊤ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«Qsp_top» := P2M_Formalism_BasicNotions_Examples__NZ_Qsp_top_f7036ba3d27e
