-- Prove2me | Theorems.hex_67.hex_2d.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_bRaw_sub_right
-- name    : Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.bRaw_sub_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:09:46.639549+00:00
-- url     : https://prove2.me/theorems/672db5a2-d124-5d80-b90d-89fc4782f27f
-- title:
--   Loc Cnt0 LAlg: b Raw sub right
-- statement:
--   The Loc Cnt0 LAlg construction uses the b Raw sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/AlgInj.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/AlgInj.lean#L11-L18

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

theorem Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.bRaw_sub_right (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (y a c : Fin (r + 1) → O) :
    bRaw O cj Z y (a - c) = bRaw O cj Z y a - bRaw O cj Z y c := by sorry
