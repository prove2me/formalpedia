-- Prove2me | Theorems.hex_79.hex_fc.Thm_GlobalTheory_ClassFin_exists_evC_eq_of_relations
-- name    : GlobalTheory.ClassFin.exists_evC_eq_of_relations
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:22.304702+00:00
-- url     : https://prove2.me/theorems/79fcc950-0831-5f58-9151-074e81a0ea42
-- title:
--   Class Fin: exists ev C eq of relations
-- statement:
--   The Class Fin construction uses the exists ev C eq of relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsClosedImageSLUnderGeneratingInvariants.lean#L28-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsClosedImageSLUnderGeneratingInvariants.lean#L28-L67

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsClosedImageSLUnderGeneratingInvariants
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
open MvPolynomial
variable {ι : Type}

theorem GlobalTheory.ClassFin.exists_evC_eq_of_relations [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ))
    (Rey : MvPolynomial (ι × ι) ℂ →ₗ[ℂ] MvPolynomial (ι × ι) ℂ) (κ : Type) [Fintype κ]
    (Φ : κ → MvPolynomial (ι × ι) ℂ) (hR : IsReynolds Γ Rey) (hΦ : ∀ k, IsInv Γ (Φ k))
    (hgen : ∀ f, IsInv Γ f → f ∈ Algebra.adjoin ℂ (Set.range Φ)) (z : κ → ℂ)
    (hz : ∀ P : MvPolynomial κ ℂ, aeval Φ P = 0 → eval z P = 0) :
    ∃ y : Matrix ι ι ℂ, z = fun k => evC (Φ k) y := by sorry
