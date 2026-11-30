-- Prove2me | Theorems.hex_8b.hex_e9.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_bvec_eq
-- name    : Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.bvec_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:13:07.123565+00:00
-- url     : https://prove2.me/theorems/8be91eee-88b0-4985-8012-92b24a5abc94
-- title:
--   Loc Cnt0 LAlg: bvec eq
-- statement:
--   The Loc Cnt0 LAlg construction uses the bvec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/DetSmulMk.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/DetSmulMk.lean#L33-L34

import Definitions.hex_3f.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_MemHeadColsIff
import Definitions.hex_b8.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_DetSmulMk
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.bvec_eq (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) :
    (fun i => Z i (Fin.last r)) = Z.mulVec (Pi.single (Fin.last r) 1) := by sorry
