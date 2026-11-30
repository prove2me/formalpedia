-- Prove2me | Theorems.hex_a3.hex_1f.Thm_GlobalTheory_Col_Interp_one_add_X_pow_sub_one_ne_zero
-- name    : GlobalTheory.Col.Interp.one_add_X_pow_sub_one_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:35:09.826984+00:00
-- url     : https://prove2.me/theorems/a31f3be5-b3d0-4c23-b994-d69b6d1c4f48
-- title:
--   Interp: one add X pow sub one ne zero
-- statement:
--   The Interp construction uses the one add X pow sub one ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/XMulMemSpanOfColemanLevels.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/XMulMemSpanOfColemanLevels.lean#L16-L21

import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_3c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_XMulMemSpanOfColemanLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Interp
variable {R : Type} [CommRing R]

theorem GlobalTheory.Col.Interp.one_add_X_pow_sub_one_ne_zero [Nontrivial R] (N : ℕ) (hN : 1 ≤ N) :
    ((1 + X : PowerSeries R) ^ N - 1) ≠ 0 := by sorry
