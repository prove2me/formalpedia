-- Prove2me | Theorems.hex_d9.hex_c6.Thm_GlobalTheory_ClassFin_exists_rat_idempotent_blk_eq_zero
-- name    : GlobalTheory.ClassFin.exists_rat_idempotent_blk_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:23:24.093324+00:00
-- url     : https://prove2.me/theorems/d9c6184c-7230-59ef-8a9d-d086c076f504
-- title:
--   Class Fin: exists rat idempotent blk eq zero
-- statement:
--   The Class Fin construction uses the exists rat idempotent blk eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatIdempotentBlockDiagPartKillsSpan.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatIdempotentBlockDiagPartKillsSpan.lean#L10-L33

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_35.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_InvariantSubspaceNotSemisimpleStatement
import Definitions.hex_ff.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatIdempotentOfAutStableSubspaceStatement
import Definitions.hex_f0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatIdempotentBlockDiagPartKillsSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.exists_rat_idempotent_blk_eq_zero : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → ¬ SS Γ → ∃ e : Matrix ι ι ℚ, e * e = e ∧ (∀ g ∈ Γ, (1 - e.map (algebraMap ℚ ℂ)) * g * e.map (algebraMap ℚ ℂ) = 0) ∧ ∃ a ∈ Submodule.span ℂ Γ, a ≠ 0 ∧ blk e a = 0 := by sorry
