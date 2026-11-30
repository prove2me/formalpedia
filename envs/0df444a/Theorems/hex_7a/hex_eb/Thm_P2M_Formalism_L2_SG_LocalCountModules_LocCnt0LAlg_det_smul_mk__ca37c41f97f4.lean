-- Prove2me | Theorems.hex_7a.hex_eb.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_det_smul_mk__ca37c41f97f4
-- name    : P2M_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_det_smul_mk__ca37c41f97f4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:50.562531+00:00
-- url     : https://prove2.me/theorems/7aebc311-b87e-5e88-a7b5-bad91b6789d2
-- title:
--   P2 M Formalism L2 SG Local Count Modules Loc Cnt0 LAlg det smul mk  ca37c41f97f4: P2 M Formalism L2 SG Local Count Modules Loc Cnt0 LAlg det smul mk  ca37c41f97f4
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Loc Cnt0 LAlg det smul mk  ca37c41f97f4 construction uses the P2 M Formalism L2 SG Local Count Modules Loc Cnt0 LAlg det smul mk  ca37c41f97f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/DetSmulMk.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/DetSmulMk.lean#L40-L48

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

theorem P2M_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_det_smul_mk__ca37c41f97f4 (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (v : Fin (r + 1) → O) :
    Z.det • (Submodule.Quotient.mk v : MbMod Z) =
      (Z.adjugate.mulVec v) (Fin.last r) • bCls Z := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«LocCnt0LAlg».«det_smul_mk'» := P2M_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_det_smul_mk__ca37c41f97f4
