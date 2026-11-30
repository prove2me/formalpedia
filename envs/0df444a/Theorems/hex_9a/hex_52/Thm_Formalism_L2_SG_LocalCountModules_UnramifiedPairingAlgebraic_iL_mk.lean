-- Prove2me | Theorems.hex_9a.hex_52.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_iL_mk
-- name    : Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.iL_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:07:02.079835+00:00
-- url     : https://prove2.me/theorems/9a52043a-beb1-514b-a367-ba2f6d3fc94d
-- title:
--   Unramified Pairing Algebraic: i L mk
-- statement:
--   The Unramified Pairing Algebraic construction uses the i L mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/LamSZero.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/LamSZero.lean#L75-L76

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
variable (hO : ∀ x ∈ O, cj x ∈ O)
include hO

theorem Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.iL_mk (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (t t' : O) (y : Fin (r + 1) → O) :
    iL O cj hO Z t t' (Submodule.Quotient.mk y) = Submodule.Quotient.mk (Sum.elim y 0) := by sorry
