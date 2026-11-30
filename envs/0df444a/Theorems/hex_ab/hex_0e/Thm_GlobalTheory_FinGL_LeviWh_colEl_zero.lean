-- Prove2me | Theorems.hex_ab.hex_0e.Thm_GlobalTheory_FinGL_LeviWh_colEl_zero
-- name    : GlobalTheory.FinGL.LeviWh.colEl_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:35:33.697195+00:00
-- url     : https://prove2.me/theorems/ab0e06fe-8d04-501b-b4e0-a2b2ab0b26d9
-- title:
--   Levi Wh: col El zero
-- statement:
--   The Levi Wh construction uses the col El zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColumnCharacterEigenSubmoduleNeBot.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColumnCharacterEigenSubmoduleNeBot.lean#L114-L115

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

theorem GlobalTheory.FinGL.LeviWh.colEl_zero {b : Fin r → ℕ} (hb : Monotone b) (k : Fin r) : colEl hb k (0 : Fin r → F) = 1 := by sorry
