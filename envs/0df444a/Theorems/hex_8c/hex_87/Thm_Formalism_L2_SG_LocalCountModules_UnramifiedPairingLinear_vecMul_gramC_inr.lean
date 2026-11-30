-- Prove2me | Theorems.hex_8c.hex_87.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_vecMul_gramC_inr
-- name    : Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.vecMul_gramC_inr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:27:06.6304+00:00
-- url     : https://prove2.me/theorems/8c87a2f3-50a2-57a7-8a63-87b289e3e9ed
-- title:
--   Unramified Pairing Linear: vec Mul gram C inr
-- statement:
--   The Unramified Pairing Linear construction uses the vec Mul gram C inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/MulVecSingleApply.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/MulVecSingleApply.lean#L27-L34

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
variable {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (T T' : E)

theorem Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.vecMul_gramC_inr (x : Ix r → E) (b : Fin (r + 1)) :
    Matrix.vecMul x (gramC cj Z T T') (Sum.inr b) =
      ∑ a, x (Sum.inl a) * cj (Z a b) - if b = Fin.last r then T' * x (Sum.inr (Fin.last r)) else 0 := by sorry
