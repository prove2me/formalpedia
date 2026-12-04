-- Prove2me | Theorems.hex_a8.hex_9b.Thm_Formalism_L2_SG_RealConjugatorData_uMat_inv_mul
-- name    : Formalism.L2.SG.RealConjugatorData.uMat_inv_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:42:51.270859+00:00
-- url     : https://prove2.me/theorems/a89b47c8-ad6d-5c1b-843c-2ec5c9957b7d
-- title:
--   Real Conjugator Data: u Mat inv mul
-- statement:
--   The Real Conjugator Data construction uses the u Mat inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealConjugatorData.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealConjugatorData.lean#L34-L38

import Definitions.hex_7e.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootCoordinatesIndex
import Definitions.hex_7b.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealConjugatorData
import Theorems.hex_4d.hex_bb.Thm_Formalism_L2_SG_Pf_WuDec_uMat_inv_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealConjugatorData
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.RealConjugatorData.uMat_inv_mul {n : ℕ} {ε : Fin n → Bool} (g : Formalism.REAL.UJ ε) : (uMat g)⁻¹ * uMat g = 1 := by sorry
