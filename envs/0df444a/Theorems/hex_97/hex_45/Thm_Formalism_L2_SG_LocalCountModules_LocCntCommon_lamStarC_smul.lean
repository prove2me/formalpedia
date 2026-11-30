-- Prove2me | Theorems.hex_97.hex_45.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_lamStarC_smul
-- name    : Formalism.L2.SG.LocalCountModules.LocCntCommon.lamStarC_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:39:31.229135+00:00
-- url     : https://prove2.me/theorems/9745b4be-7063-5383-a0d1-d99e7b1932d1
-- title:
--   Loc Cnt Common: lam Star C smul
-- statement:
--   The Loc Cnt Common construction uses the lam Star C smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/LamStarCMulVec.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/LamStarCMulVec.lean#L42-L44

import Definitions.hex_9c.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_ThetaC
import Definitions.hex_7b.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_ModularBoundZeroHolds
import Definitions.hex_aa.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_LamStarCMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {E : Type} [CommRing E] {O : Subring E} (cj : E →+* E) {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.LocCntCommon.lamStarC_smul (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (c : E) (y : Fin (r + 1) → E) :
    lamStarC cj Z (c • y) = c * lamStarC cj Z y := by sorry
