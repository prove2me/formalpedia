-- Prove2me | Theorems.hex_b1.hex_89.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_mulVec_single_apply__414edc99b31b
-- name    : P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_mulVec_single_apply__414edc99b31b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:27:18.175133+00:00
-- url     : https://prove2.me/theorems/b18920d2-9bde-512e-929d-c5cb07de967b
-- title:
--   P2 M Formalism L2 SG Local Count Modules Unramified Pairing Linear mul Vec single apply  414edc99b31b: P2 M Formalism L2 SG Local Count Modules Unramified Pairing Linear mul Vec single apply  414edc99
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Unramified Pairing Linear mul Vec single apply  414edc99b31b construction uses the P2 M Formalism L2 SG Local Count Modules Unramified Pairing Linear mul Vec single apply  414edc99b31b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/MulVecSingleApply.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/MulVecSingleApply.lean#L38-L40

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}

theorem P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_mulVec_single_apply__414edc99b31b {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (j i : Fin (r + 1)) (v : E) :
    Z.mulVec (Pi.single j v) i = Z i j * v := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«UnramifiedPairingLinear».«mulVec_single_apply'» := P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_mulVec_single_apply__414edc99b31b
