-- Prove2me | Theorems.hex_6c.hex_98.Thm_GlobalTheory_InvFormBdd_exists_form_of_bounded
-- name    : GlobalTheory.InvFormBdd.exists_form_of_bounded
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:54:49.87667+00:00
-- url     : https://prove2.me/theorems/6c98ab71-ad3a-5b24-938d-55e773dc90a1
-- title:
--   Inv Form Bdd: exists form of bounded
-- statement:
--   The Inv Form Bdd construction uses the exists form of bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantHermitianWeightForm.lean#L14-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantHermitianWeightForm.lean#L14-L94

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_f6.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEvalLeSumNormCoeff
import Definitions.hex_6f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantHermitianWeightForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open MeasureTheory Topology Matrix
open GlobalTheory GlobalTheory.InvFormBdd

theorem GlobalTheory.InvFormBdd.exists_form_of_bounded {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Matrix.GeneralLinearGroup ι ℂ)) (C : ℝ)
    (hC : ∀ h ∈ H, ∀ i j, ‖(h : Matrix ι ι ℂ) i j‖ ≤ C) :
    ∃ β : (ι → ℂ) →ₗ⋆[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ, (∀ x y, β x y = starRingEnd ℂ (β y x)) ∧
      (∀ x, x ≠ 0 → 0 < (β x x).re) ∧
      ∀ h ∈ H, ∀ x y, β ((h : Matrix ι ι ℂ) *ᵥ x) ((h : Matrix ι ι ℂ) *ᵥ y) = β x y := by sorry
