-- Prove2me | Theorems.hex_d0.hex_a1.Thm_GlobalTheory_ThetaPoisson_comp_vecMul_mem
-- name    : GlobalTheory.ThetaPoisson.comp_vecMul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:01:25.425612+00:00
-- url     : https://prove2.me/theorems/d0a1805d-5eaf-5b8e-9d97-f36db43688b4
-- title:
--   Theta Poisson: comp vec Mul mem
-- statement:
--   The Theta Poisson construction uses the comp vec Mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L23-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L23-L57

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

theorem GlobalTheory.ThetaPoisson.comp_vecMul_mem (h : GL (Fin n) 𝔸[K]) {F : (Fin n → 𝔸[K]) → ℂ} (hF : F ∈ schwartzBruhatPi K (Fin n)) :
    (fun x => F (x ᵥ* (h : Matrix (Fin n) (Fin n) 𝔸[K]))) ∈ schwartzBruhatPi K (Fin n) := by sorry
