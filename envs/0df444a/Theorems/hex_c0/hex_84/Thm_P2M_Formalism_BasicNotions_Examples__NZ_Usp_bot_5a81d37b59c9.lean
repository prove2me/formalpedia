-- Prove2me | Theorems.hex_c0.hex_84.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Usp_bot_5a81d37b59c9
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_Usp_bot_5a81d37b59c9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:33:12.255587+00:00
-- url     : https://prove2.me/theorems/c084de5e-a1aa-56d3-ad16-808fa66abd0f
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Usp bot 5a81d37b59c9: P2 M Formalism Basic Notions Examples  NZ Usp bot 5a81d37b59c9
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Usp bot 5a81d37b59c9 construction uses the P2 M Formalism Basic Notions Examples  NZ Usp bot 5a81d37b59c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L20-L21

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_Usp_bot_5a81d37b59c9 {μ} (he : S.eOp μ = LinearMap.id) (hi : Function.Injective (S.iota μ)) : S.Usp μ = ⊥ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«Usp_bot» := P2M_Formalism_BasicNotions_Examples__NZ_Usp_bot_5a81d37b59c9
