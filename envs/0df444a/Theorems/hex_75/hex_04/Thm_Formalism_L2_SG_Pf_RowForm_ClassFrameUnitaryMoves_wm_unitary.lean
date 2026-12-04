-- Prove2me | Theorems.hex_75.hex_04.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_wm_unitary
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.wm_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:45:26.949428+00:00
-- url     : https://prove2.me/theorems/750480aa-657c-508e-a6ed-886f1864b4e5
-- title:
--   Class Frame Unitary Moves: wm unitary
-- statement:
--   The Class Frame Unitary Moves construction uses the wm unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameMoveH.lean#L251-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameMoveH.lean#L251-L263

import Mathlib
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
variable {n r k : ℕ}
variable {ε : Fin n → Bool}
variable (F : PtRepPf.Fr ε r k)

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.wm_unitary (g : Formalism.REAL.UJ ε) (he : ∀ c, uMat g *ᵥ F.e c = F.e c) (hz : uMat g *ᵥ F.z = F.z) :
    wm ε F.wb (uMat g) ∈ Matrix.unitaryGroup (Fin k) ℂ := by sorry
