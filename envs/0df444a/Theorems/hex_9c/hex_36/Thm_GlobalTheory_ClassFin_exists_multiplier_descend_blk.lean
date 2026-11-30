-- Prove2me | Theorems.hex_9c.hex_36.Thm_GlobalTheory_ClassFin_exists_multiplier_descend_blk
-- name    : GlobalTheory.ClassFin.exists_multiplier_descend_blk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:05:34.612882+00:00
-- url     : https://prove2.me/theorems/9c367e2b-1d12-539f-822f-219c2209d942
-- title:
--   Class Fin: exists multiplier descend blk
-- statement:
--   The Class Fin construction uses the exists multiplier descend blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMultiplierDescendBlockDiagPartOfRatIdempot.lean#L82-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMultiplierDescendBlockDiagPartOfRatIdempot.lean#L82-L113

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_38.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNilpotentTmulSubTmulOfConstOnFibresStatement
import Definitions.hex_18.hex_57.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCommonDenominatorNilpotentCoboundaryStatement
import Definitions.hex_80.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsMultiplierDescendBlockDiagPartOfRatIdempot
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

theorem GlobalTheory.ClassFin.exists_multiplier_descend_blk :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ), pts Γ ℂ ⊆ Γ → Γ.Nonempty → ∀ s : Finset (MvPolynomial (ι × ι) ℂ), (∀ f ∈ s, ∀ x ∈ Γ, ∀ x' ∈ Γ, blk e x = blk e x' → evC f x = evC f x') → ∃ b : MvPolynomial (ι × ι) ℂ, (∃ x ∈ Γ, evC b (blk e x) ≠ 0) ∧ ∀ f ∈ s, ∃ b' : MvPolynomial (ι × ι) ℂ, ∀ x ∈ Γ, evC b (blk e x) * evC f x = evC b' (blk e x) := by sorry
