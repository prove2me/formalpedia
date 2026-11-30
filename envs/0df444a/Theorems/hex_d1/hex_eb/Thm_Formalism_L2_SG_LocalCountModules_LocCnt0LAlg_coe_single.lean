-- Prove2me | Theorems.hex_d1.hex_eb.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_coe_single
-- name    : Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.coe_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:11:01.690276+00:00
-- url     : https://prove2.me/theorems/d1eb37dc-c68b-5fb3-be42-0d842afec6c5
-- title:
--   Loc Cnt0 LAlg: coe single
-- statement:
--   The Loc Cnt0 LAlg construction uses the coe single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/AlgInj.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/AlgInj.lean#L30-L36

import Definitions.hex_2c.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgDefs
import Definitions.hex_3a.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.coe_single (a : Fin (r + 1)) :
    (fun j => (((Pi.single a (1 : O) : Fin (r + 1) → O) j : O) : E)) = Pi.single a 1 := by sorry
