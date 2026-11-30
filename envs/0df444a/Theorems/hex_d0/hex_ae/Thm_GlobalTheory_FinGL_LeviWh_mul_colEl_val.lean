-- Prove2me | Theorems.hex_d0.hex_ae.Thm_GlobalTheory_FinGL_LeviWh_mul_colEl_val
-- name    : GlobalTheory.FinGL.LeviWh.mul_colEl_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:08.282246+00:00
-- url     : https://prove2.me/theorems/d0ae36ee-c183-51ab-b74a-6d8adbbf4594
-- title:
--   Levi Wh: mul col El val
-- statement:
--   The Levi Wh construction uses the mul col El val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColumnCharacterEigenSubmoduleNeBot.lean#L155-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColumnCharacterEigenSubmoduleNeBot.lean#L155-L169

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

theorem GlobalTheory.FinGL.LeviWh.mul_colEl_val {b : Fin r → ℕ} (hb : Monotone b) (k : Fin r) (x : Fin r → F) {u : blockTri (κ := F) b}
    (hu : u ∈ colSet F b (k.val + 1)) (i j : Fin r) :
    (((u * colEl hb k x : blockTri (κ := F) b) : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i j =
      ((u : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i j + if i < k ∧ j = k then x i else 0 := by sorry
