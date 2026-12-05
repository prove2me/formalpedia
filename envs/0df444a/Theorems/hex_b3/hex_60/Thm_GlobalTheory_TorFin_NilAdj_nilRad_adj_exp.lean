-- Prove2me | Theorems.hex_b3.hex_60.Thm_GlobalTheory_TorFin_NilAdj_nilRad_adj_exp
-- name    : GlobalTheory.TorFin.NilAdj.nilRad_adj_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:16:40.805657+00:00
-- url     : https://prove2.me/theorems/b3600594-9d2c-5a3f-addd-3e5aa12e656e
-- title:
--   Nil Adj: nil Rad adj exp
-- statement:
--   The Nil Adj construction uses the nil Rad adj exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilradicalAdjointExpStable.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilradicalAdjointExpStable.lean#L83-L88

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.NilAdj

theorem GlobalTheory.TorFin.NilAdj.nilRad_adj_exp : ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) ℂ), Jᴴ = J → IsUnit J.det → ∀ (x : Fin n → ℂ)
    (Y : Matrix (Fin n) (Fin n) ℂ), Y ∈ nilRad J x → J⁻¹ * Yᴴ * J ∈ nilRad J x ∧ NormedSpace.exp Y - 1 ∈ nilRad J x := by sorry
