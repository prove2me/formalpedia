-- Prove2me | Theorems.hex_bc.hex_63.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_tri
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.tri
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:45:34.969844+00:00
-- url     : https://prove2.me/theorems/bc6373cf-3684-5c7f-bde1-d901fbac088b
-- title:
--   Class Frame Unitary Moves: tri
-- statement:
--   The Class Frame Unitary Moves construction uses the tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameMoveH.lean#L52-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameMoveH.lean#L52-L86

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

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.tri (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (hM : InS e z M) :
    ∃ Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, Q.IsUpperTriangular ∧ (∀ b, Q b b = 1) ∧
      ∀ b, M *ᵥ fam e z b = ∑ c, Q c b • fam e z c := by sorry
