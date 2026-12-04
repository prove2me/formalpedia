-- Prove2me | Theorems.hex_76.hex_89.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_xPr_move
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.xPr_move
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:44:24.290411+00:00
-- url     : https://prove2.me/theorems/7689b8cc-3887-5024-ac1b-33ae4db96e11
-- title:
--   Class Frame Unitary Moves: x Pr move
-- statement:
--   The Class Frame Unitary Moves construction uses the x Pr move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameMoveH.lean#L136-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameMoveH.lean#L136-L150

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

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.xPr_move (Z₂ Z Q' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (G₂ G Nm Am : Matrix (Fin n) (Fin n) ℂ)
    (f' : Fin (r + 1) → Fin n → ℂ) (hG : ∀ b, G₂ *ᵥ f' b = Nm *ᵥ (Am *ᵥ ∑ c, Q' c b • (G *ᵥ f' c)))
    (hc : (Q' * adjugate Z₂) *ᵥ Pi.single (Fin.last r) 1 = adjugate Z *ᵥ Pi.single (Fin.last r) 1) :
    xPr Z₂ G₂ f' = Nm *ᵥ (Am *ᵥ xPr Z G f') := by sorry
