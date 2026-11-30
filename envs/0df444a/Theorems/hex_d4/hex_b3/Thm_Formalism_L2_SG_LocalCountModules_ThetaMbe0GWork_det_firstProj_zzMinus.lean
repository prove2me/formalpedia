-- Prove2me | Theorems.hex_d4.hex_b3.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_det_firstProj_zzMinus
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.det_firstProj_zzMinus
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:13:06.604458+00:00
-- url     : https://prove2.me/theorems/d4b37a7c-d2b9-5e2a-a83c-2cb72e0f8c55
-- title:
--   Theta Mbe0 GWork: det first Proj zz Minus
-- statement:
--   The Theta Mbe0 GWork construction uses the det first Proj zz Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/LeadingMinorSecondProj.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/LeadingMinorSecondProj.lean#L56-L63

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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.det_firstProj_zzMinus (hs : M.split = some g) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : F) :
    ph1 g (ZZm g Zh T T').det = ((g.q : F)⁻¹) ^ (r + 1) * ph1 g Zh.det := by sorry
