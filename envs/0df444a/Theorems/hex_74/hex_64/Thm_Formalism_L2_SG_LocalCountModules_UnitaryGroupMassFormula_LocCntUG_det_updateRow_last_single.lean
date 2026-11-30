-- Prove2me | Theorems.hex_74.hex_64.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_det_updateRow_last_single
-- name    : Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.det_updateRow_last_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:34:33.509382+00:00
-- url     : https://prove2.me/theorems/746462a3-348c-509a-976d-49cdab7f428e
-- title:
--   Loc Cnt UG: det update Row last single
-- statement:
--   The Loc Cnt UG construction uses the det update Row last single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/DetUpdateRowLastSingle.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/DetUpdateRowLastSingle.lean#L36-L49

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

theorem Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.det_updateRow_last_single (A : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    (A.updateRow (Fin.last r) (Pi.single (Fin.last r) 1)).det =
      (A.submatrix Fin.castSucc Fin.castSucc).det := by sorry
