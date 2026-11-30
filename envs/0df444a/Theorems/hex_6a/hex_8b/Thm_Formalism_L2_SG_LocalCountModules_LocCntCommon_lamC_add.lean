-- Prove2me | Theorems.hex_6a.hex_8b.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_lamC_add
-- name    : Formalism.L2.SG.LocalCountModules.LocCntCommon.lamC_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:47:25.681512+00:00
-- url     : https://prove2.me/theorems/6a8ba727-b711-56e4-a17b-42ebe0d43c7e
-- title:
--   Loc Cnt Common: lam C add
-- statement:
--   The Loc Cnt Common construction uses the lam C add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/LamStarCMulVec.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/LamStarCMulVec.lean#L20-L22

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

theorem Formalism.L2.SG.LocalCountModules.LocCntCommon.lamC_add (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (y y' : Fin (r + 1) → E) :
    lamC Z (y + y') = lamC Z y + lamC Z y' := by sorry
