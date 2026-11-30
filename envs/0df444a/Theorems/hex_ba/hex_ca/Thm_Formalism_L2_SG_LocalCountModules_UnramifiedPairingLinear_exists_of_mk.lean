-- Prove2me | Theorems.hex_ba.hex_ca.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_exists_of_mk
-- name    : Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.exists_of_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:18:56.217129+00:00
-- url     : https://prove2.me/theorems/bacaeaf3-9381-56d2-a26e-f1189c656b54
-- title:
--   Unramified Pairing Linear: exists of mk
-- statement:
--   The Unramified Pairing Linear construction uses the exists of mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/BRawHeadColsRight.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/BRawHeadColsRight.lean#L22-L31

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
variable {R : Type} [CommRing R] {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.exists_of_mk {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) R} {v : Fin (r + 1) → R} {c : R}
    (hv : (Submodule.Quotient.mk v : MbMod Z) = c • bCls Z) : ∃ w, v = Z.mulVec w := by sorry
