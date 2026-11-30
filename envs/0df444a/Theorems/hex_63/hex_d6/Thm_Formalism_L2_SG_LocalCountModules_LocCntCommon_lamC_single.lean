-- Prove2me | Theorems.hex_63.hex_d6.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_lamC_single
-- name    : Formalism.L2.SG.LocalCountModules.LocCntCommon.lamC_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:47:34.743709+00:00
-- url     : https://prove2.me/theorems/63d6c6fc-fc34-5c19-a73e-0fce710b37d7
-- title:
--   Loc Cnt Common: lam C single
-- statement:
--   The Loc Cnt Common construction uses the lam C single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/LamStarCMulVec.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/LamStarCMulVec.lean#L32-L36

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

theorem Formalism.L2.SG.LocalCountModules.LocCntCommon.lamC_single (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (hD0 : (Z.submatrix Fin.castSucc Fin.castSucc).det = 0) (c : E) :
    lamC Z (Pi.single (Fin.last r) c) = 0 := by sorry
