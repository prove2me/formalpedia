-- Prove2me | Theorems.hex_d2.hex_e3.Thm_Formalism_MainNotions_BoundaryLocalData_familyPacket_of_uniformPacket
-- name    : Formalism.MainNotions.BoundaryLocalData.familyPacket_of_uniformPacket
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:10:04.323487+00:00
-- url     : https://prove2.me/theorems/d2e382c0-b804-51af-b1d6-07e7b5c3c6fd
-- title:
--   Boundary Local Data: family Packet of uniform Packet
-- statement:
--   The Boundary Local Data construction uses the family Packet of uniform Packet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/BoundaryLocalData.lean#L455-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/BoundaryLocalData.lean#L455-L457

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BoundaryLocalData
open Formalism.BasicNotions NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
attribute [instance] LocB.xAdd LocB.xMod LocB.iRr LocB.iRd LocB.iRl LocB.iRn LocB.iRi LocB.iYa LocB.iYm
  LocB.iXa LocB.iXm LocB.iSg LocB.iSk LocB.iSm LocB.iSt LocB.fbAdd LocB.fbMod
variable (D : Formalism.BasicNotions.D7) (X : ModuliIntegralCharts.Prov D)
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
variable (XF : BaseObjectsAlongFamily Fm) (YF : ProvF Fm XF)

theorem Formalism.MainNotions.BoundaryLocalData.familyPacket_of_uniformPacket {𝒪 : ObjClass} {ka : ℝ} (h : UniformExportStatement 𝒪 ka) (hO : InClass Fm XF YF 𝒪) :
    FamilyPacketImplication Fm XF YF ka := by sorry
