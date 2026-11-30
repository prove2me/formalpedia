-- Prove2me | Theorems.hex_a6.hex_cb.Thm_GlobalTheory_CentAtP_exists_conj_ne
-- name    : GlobalTheory.CentAtP.exists_conj_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:35:08.172141+00:00
-- url     : https://prove2.me/theorems/a6cb71c3-7561-59ae-85a7-566185806b0e
-- title:
--   Cent At P: exists conj ne
-- statement:
--   The Cent At P construction uses the exists conj ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitIdempotentConjugation.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitIdempotentConjugation.lean#L13-L21

import Mathlib
import Definitions.hex_65.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSimR
import Definitions.hex_5c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapInjective
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitIdempotentConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.CentTorus GlobalTheory.CentAtP
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CentAtP
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CentAtP.exists_conj_ne (G : HTGroup p) : ∃ x ∈ G.Kq, IsCMField.complexConj G.F x ≠ x := by sorry
