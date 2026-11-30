-- Prove2me | Theorems.hex_b5.hex_32.Thm_GlobalTheory_ThetaPoisson_vecMul_map_inv
-- name    : GlobalTheory.ThetaPoisson.vecMul_map_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:14:35.974084+00:00
-- url     : https://prove2.me/theorems/b5320b62-91fd-48d5-bc4c-17f1f4f40d6d
-- title:
--   Theta Poisson: vec Mul map inv
-- statement:
--   The Theta Poisson construction uses the vec Mul map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L18-L21

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaPoisson
open NumberField MeasureTheory Matrix GroundTheory.Global GroundTheory.Automorphic.GJMatrix GlobalTheory.CuspRep
open GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing nonZeroDivisors SchwartzMap FourierTransform ContDiff Classical ENNReal
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.ThetaPoisson.vecMul_map_inv {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (g : GL (Fin n) R) (x : Fin n → S) :
    (x ᵥ* (g : Matrix (Fin n) (Fin n) R).map ρ) ᵥ* ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map ρ = x := by sorry
