-- Prove2me | Theorems.hex_c9.hex_98.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_cjT_mulVec_coe
-- name    : Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.cjT_mulVec_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:38:23.242343+00:00
-- url     : https://prove2.me/theorems/c99847c9-454d-5417-88f0-670f52492ce7
-- title:
--   Unramified Pairing Linear: cj T mul Vec coe
-- statement:
--   The Unramified Pairing Linear construction uses the cj T mul Vec coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/BRawHeadColsRight.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/BRawHeadColsRight.lean#L45-L48

import Definitions.hex_3a.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgInj
import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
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

theorem Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.cjT_mulVec_coe (hO : ∀ x ∈ O, cj x ∈ O) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O)
    (w : Fin (r + 1) → O) (b : Fin (r + 1)) :
    (((cjT O cj hO Z).mulVec w b : O) : E) = ∑ a, cj ((Z.map O.subtype) a b) * (w a : E) := by sorry
