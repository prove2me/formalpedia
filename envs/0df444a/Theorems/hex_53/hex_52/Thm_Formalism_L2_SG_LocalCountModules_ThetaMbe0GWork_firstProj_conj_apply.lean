-- Prove2me | Theorems.hex_53.hex_52.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_conj_apply
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.firstProj_conj_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:02:50.289114+00:00
-- url     : https://prove2.me/theorems/5352ed5a-9f32-5581-8716-800bc745b5e2
-- title:
--   Theta Mbe0 GWork: first Proj conj apply
-- statement:
--   The Theta Mbe0 GWork construction uses the first Proj conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/FirstProjConjApply.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/FirstProjConjApply.lean#L15-L15

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_SecondProjConjEqFirstProj
import Definitions.hex_cb.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_FirstProjConjApply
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.firstProj_conj_apply (x : E) : ph1 g (M.L.cj x) = ph2 g x := by sorry
