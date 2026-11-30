-- Prove2me | Theorems.hex_86.hex_7c.Thm_GlobalTheory_ClassFin_CosetSep_vanC_sup_eq_top
-- name    : GlobalTheory.ClassFin.CosetSep.vanC_sup_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:16:12.79181+00:00
-- url     : https://prove2.me/theorems/867cf79b-1f79-4aa3-b6c4-7c60ae094fcb
-- title:
--   Coset Sep: van C sup eq top
-- statement:
--   The Coset Sep construction uses the van C sup eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsLeftInvariantPolySeparatingCoset.lean#L82-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsLeftInvariantPolySeparatingCoset.lean#L82-L111

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftInvariantPolySeparatingCoset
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
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.CosetSep
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ClassFin.CosetSep.vanC_sup_eq_top {Γ : Set (Matrix ι ι ℂ)} (hΓ : IsQGroup Γ) {y : Matrix ι ι ℂ} (hy : y.det = 1)
    (hyΓ : y ∉ Γ) : vanC Γ ⊔ vanC ((fun g => g * y) '' Γ) = ⊤ := by sorry
