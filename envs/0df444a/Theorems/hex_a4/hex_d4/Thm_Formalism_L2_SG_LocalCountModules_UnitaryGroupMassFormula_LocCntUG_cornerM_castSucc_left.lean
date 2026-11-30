-- Prove2me | Theorems.hex_a4.hex_d4.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_cornerM_castSucc_left
-- name    : Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.cornerM_castSucc_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:03:18.223858+00:00
-- url     : https://prove2.me/theorems/a4d42bcd-3304-55b8-9fe8-752eb45707ab
-- title:
--   Loc Cnt UG: corner M cast Succ left
-- statement:
--   The Loc Cnt UG construction uses the corner M cast Succ left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/DetUpdateRowLastSingle.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/DetUpdateRowLastSingle.lean#L14-L16

import Definitions.hex_13.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_Common
import Definitions.hex_55.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DetUpdateRowLastSingle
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {R : Type} [CommRing R] {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.cornerM_castSucc_left (c : R) (a : Fin r) (b : Fin (r + 1)) :
    cornerM r c a.castSucc b = 0 := by sorry
