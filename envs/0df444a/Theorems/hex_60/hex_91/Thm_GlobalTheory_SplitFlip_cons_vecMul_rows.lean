-- Prove2me | Theorems.hex_60.hex_91.Thm_GlobalTheory_SplitFlip_cons_vecMul_rows
-- name    : GlobalTheory.SplitFlip.cons_vecMul_rows
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:21:59.865145+00:00
-- url     : https://prove2.me/theorems/6091e84a-b82e-5b00-bcd8-82ee3f17404f
-- title:
--   Split Flip: cons vec Mul rows
-- statement:
--   The Split Flip construction uses the cons vec Mul rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L74-L77

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
variable {n : ℕ}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SplitFlip.cons_vecMul_rows (u : k) (c : Fin n → k) (Y : Matrix (Fin (n + 1)) D k) :
    (Fin.cons u c : Fin (n + 1) → k) ᵥ* Y = u • Y.row 0 + c ᵥ* Y.submatrix Fin.succ id := by sorry
