-- Prove2me | Theorems.hex_51.hex_74.Thm_GlobalTheory_FinGL_LeviWh_colEl_neg_mul
-- name    : GlobalTheory.FinGL.LeviWh.colEl_neg_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:35:32.118306+00:00
-- url     : https://prove2.me/theorems/51749033-a320-5c31-8ceb-be00d288d8f4
-- title:
--   Levi Wh: col El neg mul
-- statement:
--   The Levi Wh construction uses the col El neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColumnCharacterEigenSubmoduleNeBot.lean#L117-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColumnCharacterEigenSubmoduleNeBot.lean#L117-L153

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_2a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColumnCharacterEigenSubmoduleNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.LeviWh.colEl_neg_mul {b : Fin r → ℕ} (hb : Monotone b) (k : Fin r) (x : Fin r → F) {u : blockTri (κ := F) b}
    (hu : u ∈ colSet F b k.val)
    (hx : ∀ i, i < k → x i = ((u : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i k) :
    colEl hb k (-x) * u ∈ colSet F b (k.val + 1) ∧
      edgeSum (blkEdge b) ((colEl hb k (-x) * u : blockTri (κ := F) b) : GL (Fin r) F) =
        edgeSum (fun i j => blkEdge b i j ∧ k < j) (u : GL (Fin r) F) := by sorry
