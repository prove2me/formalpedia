-- Prove2me | Theorems.hex_97.hex_cf.Thm_GlobalTheory_T_inv_unitriangular_move_frame_mem_flagSubspace
-- name    : GlobalTheory.T.inv_unitriangular_move_frame_mem_flagSubspace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:40:46.97226+00:00
-- url     : https://prove2.me/theorems/97cf2634-09b4-54f6-9000-1951fcdf971f
-- title:
--   T: inv unitriangular move frame mem flag Subspace
-- statement:
--   The T construction uses the inv unitriangular move frame mem flag Subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InvUnitriangularMoveFrameMemFlagSubspaceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InvUnitriangularMoveFrameMemFlagSubspaceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvUnitriangularMoveFrameMemFlagSubspace
import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvUnitriangularMoveFrameMemFlagSubspaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inv_unitriangular_move_frame_mem_flagSubspace : ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E] [inst_2 : StarRing E] {S : HSpace E} {r : ℕ} {T : E} (F : LFlag S r T) (a : S.V ≃ₗ[E] S.V), (∀ b : Fin (r + 1), a (frame F b) - frame F b ∈ Xflag F b.val) → ∀ b : Fin (r + 1), a⁻¹ (frame F b) - frame F b ∈ Xflag F b.val := by sorry
