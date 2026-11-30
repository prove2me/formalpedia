-- Prove2me | Theorems.hex_9b.hex_9a.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamL_e__5e5aa480de90
-- name    : P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamL_e__5e5aa480de90
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:07:09.195662+00:00
-- url     : https://prove2.me/theorems/9b9a32f2-a802-57de-82b6-359b45a62761
-- title:
--   P2 M Formalism L2 SG Local Count Modules Unramified Pairing Algebraic lam L e  5e5aa480de90: P2 M Formalism L2 SG Local Count Modules Unramified Pairing Algebraic lam L e  5e5aa480de90
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Unramified Pairing Algebraic lam L e  5e5aa480de90 construction uses the P2 M Formalism L2 SG Local Count Modules Unramified Pairing Algebraic lam L e  5e5aa480de90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/LamSZero.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/LamSZero.lean#L17-L20

import Definitions.hex_d8.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LamSMulVec
import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_b0.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_LamSZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}

theorem P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamL_e__5e5aa480de90 (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) :
    lamL O Z (Pi.single (Fin.last r) 1) = kap O Z := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«UnramifiedPairingAlgebraic».«lamL_e'» := P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamL_e__5e5aa480de90
