-- Prove2me | Theorems.hex_bf.hex_13.Thm_P2M_PI_SchurPlaces_Geo_uMat_inv_mul___0c37ce14f56f
-- name    : P2M_PI_SchurPlaces_Geo_uMat_inv_mul___0c37ce14f56f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:45:56.930732+00:00
-- url     : https://prove2.me/theorems/bf1343bf-8d99-5d5d-8471-6e442324adb0
-- title:
--   P2 M PI Schur Places Geo u Mat inv mul   0c37ce14f56f: P2 M PI Schur Places Geo u Mat inv mul   0c37ce14f56f
-- statement:
--   The P2 M PI Schur Places Geo u Mat inv mul   0c37ce14f56f construction uses the P2 M PI Schur Places Geo u Mat inv mul   0c37ce14f56f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SubOneMulVecFix.lean#L193-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SubOneMulVecFix.lean#L193-L194

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_90.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SmatUnitary
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open PI PI.SchurPlaces PI.SchurPlaces.Geo
open PI.SchurPlaces Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_PI_SchurPlaces_Geo_uMat_inv_mul___0c37ce14f56f {n : ℕ} {ε : Fin n → Bool} (a : Formalism.REAL.UJ ε) : uMat a⁻¹ * uMat a = 1 := by sorry

alias «PI».«SchurPlaces».«Geo».«uMat_inv_mul''» := P2M_PI_SchurPlaces_Geo_uMat_inv_mul___0c37ce14f56f
