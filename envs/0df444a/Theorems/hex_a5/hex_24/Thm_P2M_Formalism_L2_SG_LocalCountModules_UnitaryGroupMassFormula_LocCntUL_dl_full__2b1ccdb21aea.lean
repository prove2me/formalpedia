-- Prove2me | Theorems.hex_a5.hex_24.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_dl_full__2b1ccdb21aea
-- name    : P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_dl_full__2b1ccdb21aea
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:51.421134+00:00
-- url     : https://prove2.me/theorems/a524d9c8-f021-57d8-bf7d-7d5770d247b3
-- title:
--   P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Loc Cnt UL dl full  2b1ccdb21aea: P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Loc Cnt UL dl full  2b1ccdb21a
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Loc Cnt UL dl full  2b1ccdb21aea construction uses the P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Loc Cnt UL dl full  2b1ccdb21aea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/CornerDeterminantCounts/LocCntULOf.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/CornerDeterminantCounts/LocCntULOf.lean#L16-L19

import Definitions.hex_81.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_ThetaMbeU
import Definitions.hex_af.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_LocCntULOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_dl_full__2b1ccdb21aea (H : HermSp M V) {r : ℕ} (f f' : Fin (r + 1) → V) :
    H.Dl f f' (r + 1) = (H.Zhat f f').det := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«UnitaryGroupMassFormula».«LocCntUL».«dl_full'» := P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_dl_full__2b1ccdb21aea
