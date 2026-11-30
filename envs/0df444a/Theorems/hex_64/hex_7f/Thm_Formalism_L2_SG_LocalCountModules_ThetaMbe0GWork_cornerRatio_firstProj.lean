-- Prove2me | Theorems.hex_64.hex_7f.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_cornerRatio_firstProj
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.cornerRatio_firstProj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:16:15.63769+00:00
-- url     : https://prove2.me/theorems/647f6e4f-128a-5465-9c06-e1997c2a86eb
-- title:
--   Theta Mbe0 GWork: corner Ratio first Proj
-- statement:
--   The Theta Mbe0 GWork construction uses the corner Ratio first Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/LeadingMinorSecondProj.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/LeadingMinorSecondProj.lean#L98-L106

import Definitions.hex_6b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ZzMinusSecondProjTranspose
import Definitions.hex_b1.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_LeadingMinorSecondProj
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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.cornerRatio_firstProj (hs : M.split = some g) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : F)
    (hu : IsUnit Zh.det) :
    ph1 g (kapR (ZZm g Zh T T')) = (g.q : F) * ph1 g (Zh.submatrix Fin.castSucc Fin.castSucc).det /
      ph1 g Zh.det := by sorry
