-- Prove2me | Theorems.hex_8f.hex_c9.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_mem_headCols
-- name    : Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.mem_headCols
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:18:59.423225+00:00
-- url     : https://prove2.me/theorems/8fc92386-1329-5474-a364-95b8197629d2
-- title:
--   Unramified Pairing Linear: mem head Cols
-- statement:
--   The Unramified Pairing Linear construction uses the mem head Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/BRawHeadColsRight.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/BRawHeadColsRight.lean#L13-L20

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

theorem Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.mem_headCols {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) R} {y : Fin (r + 1) → R}
    (hy : y ∈ headCols Z) : ∃ w : Fin (r + 1) → R, w (Fin.last r) = 0 ∧ y = Z.mulVec w := by sorry
