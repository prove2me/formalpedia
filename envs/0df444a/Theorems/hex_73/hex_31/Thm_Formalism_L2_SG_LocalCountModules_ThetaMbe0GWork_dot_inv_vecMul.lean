-- Prove2me | Theorems.hex_73.hex_31.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_dot_inv_vecMul
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.dot_inv_vecMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:00:11.205675+00:00
-- url     : https://prove2.me/theorems/73317359-f464-59a7-a79f-336e618a3ed1
-- title:
--   Theta Mbe0 GWork: dot inv vec Mul
-- statement:
--   The Theta Mbe0 GWork construction uses the dot inv vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/SecondProjDiagonalEmbed.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/SecondProjDiagonalEmbed.lean#L139-L141

import Definitions.hex_94.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_GramMapSecondProjTranspose
import Definitions.hex_dd.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_SecondProjDiagonalEmbed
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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.dot_inv_vecMul {n : Type} [Fintype n] [DecidableEq n] (G : Matrix n n F) (hG : IsUnit G.det)
    (lam x : n → F) : dotProduct (Matrix.vecMul lam G) (Matrix.mulVec G⁻¹ x) = dotProduct lam x := by sorry
