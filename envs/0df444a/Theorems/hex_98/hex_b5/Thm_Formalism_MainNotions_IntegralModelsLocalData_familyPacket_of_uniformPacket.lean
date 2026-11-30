-- Prove2me | Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_IntegralModelsLocalData_familyPacket_of_uniformPacket
-- name    : Formalism.MainNotions.IntegralModelsLocalData.familyPacket_of_uniformPacket
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:04:07.595149+00:00
-- url     : https://prove2.me/theorems/98b5f2c1-5042-5b4c-b487-a6c1c4b42741
-- title:
--   Integral Models Local Data: family Packet of uniform Packet
-- statement:
--   The Integral Models Local Data construction uses the family Packet of uniform Packet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/IntegralModelsLocalData.lean#L132-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/IntegralModelsLocalData.lean#L132-L133

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Theorems.hex_24.hex_9b.Thm_Formalism_MainNotions_ModuliIntegralCharts_familyPacket_of_uniformPacket

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralModelsLocalData
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts
variable (D : D7) (XD : DivX D) (X : Prov D XD)
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
variable (XF : ProvF Fm)

theorem Formalism.MainNotions.IntegralModelsLocalData.familyPacket_of_uniformPacket {𝒪 : ObjClass} (h : UniformExportStatement 𝒪) (hO : InClass Fm XF 𝒪) : FamilyPacketImplication Fm XF := by sorry
