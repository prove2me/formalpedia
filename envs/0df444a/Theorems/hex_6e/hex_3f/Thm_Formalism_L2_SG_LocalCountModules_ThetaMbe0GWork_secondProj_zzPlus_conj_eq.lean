-- Prove2me | Theorems.hex_6e.hex_3f.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_secondProj_zzPlus_conj_eq
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.secondProj_zzPlus_conj_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:22:05.291533+00:00
-- url     : https://prove2.me/theorems/6e3f3251-35a1-5320-abee-143d35827309
-- title:
--   Theta Mbe0 GWork: second Proj zz Plus conj eq
-- statement:
--   The Theta Mbe0 GWork construction uses the second Proj zz Plus conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/SecondProjZzPlusConjEq.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/SecondProjZzPlusConjEq.lean#L58-L61

import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead
import Definitions.hex_e4.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_SecondProjConjApply
import Definitions.hex_b5.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_SecondProjZzPlusConjEq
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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.secondProj_zzPlus_conj_eq (hs : M.split = some g) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : F)
    (a b : Fin (r + 1)) :
    ph2 g (HermSp.ZZplusOf M (Zh.map M.L.cj) T T' a b) =
      -(ph1 g (Zh b a) / (g.q : F)) - cor r a b (T' / (g.q : F)) := by sorry
