-- Prove2me | Theorems.hex_c4.hex_35.Thm_GlobalTheory_FinGL_LeviWh_corner_nil_mul
-- name    : GlobalTheory.FinGL.LeviWh.corner_nil_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:15:03.499162+00:00
-- url     : https://prove2.me/theorems/c435ef69-37d7-5142-a4d3-628e42f7f71d
-- title:
--   Levi Wh: corner nil mul
-- statement:
--   The Levi Wh construction uses the corner nil mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviWhittakerColumnCharacterEigenVecMulNeBot.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviWhittakerColumnCharacterEigenVecMulNeBot.lean#L25-L37

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_fc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBot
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
variable {F : Type} [Field F] {r : ℕ} {k : Fin r} {H U : Matrix (Fin r) (Fin r) F}

theorem GlobalTheory.FinGL.LeviWh.corner_nil_mul (hH : ∀ i j, H i j ≠ (1 : Matrix (Fin r) (Fin r) F) i j → i < k ∧ j < k)
    (hU : ∀ i j : Fin r, j.val < k.val → U i j = (1 : Matrix (Fin r) (Fin r) F) i j) :
    (U - 1) * H = U - 1 := by sorry
