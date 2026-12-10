-- Prove2me | Theorems.hex_8e.hex_ae.Thm_GlobalTheory_KeepOrth_aeval_lapOp_comm
-- name    : GlobalTheory.KeepOrth.aeval_lapOp_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T21:04:45.650729+00:00
-- url     : https://prove2.me/theorems/8eaef864-4b0e-56cf-9f0e-6d4c72eb0957
-- title:
--   Keep Orth: aeval lap Op comm
-- statement:
--   The Keep Orth construction uses the aeval lap Op comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PetEqZeroOfOrthogonal.lean#L274-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PetEqZeroOfOrthogonal.lean#L274-L291

import Mathlib
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_62.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaplacianPolynomialKillsHarishChandraFinit
import Definitions.hex_cd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaplacianPolynomialKernelOfPolynomialLaplacian
import Definitions.hex_47.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKType
import Definitions.hex_a3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLImageBallMemNhds
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_bf.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PetEqZeroOfOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Petersson Formalism.L2.Host
open Filter Topology GlobalTheory.HCAlpha GlobalTheory.ExpDeriv
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.KeepOrth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {ω : HChar E} (μ : Measure (GA E a)) [μ.IsHaarMeasure] {ψ : GA E a → ℂ}
variable {V : Submodule ℂ (Sm E a)}

theorem GlobalTheory.KeepOrth.aeval_lapOp_comm (hl : ∀ X, ∀ φ ∈ V, lie E a X φ ∈ V) (T : V →ₗ[ℂ] Sm E a)
    (hT : ∀ X (φ : V), T ⟨_, hl X _ φ.2⟩ = lie E a X (T φ)) (p : Polynomial ℂ) (φ : V) :
    ∃ h : Polynomial.aeval (lapOp E a) p φ.1 ∈ V, T ⟨_, h⟩ = Polynomial.aeval (lapOp E a) p (T φ) := by sorry
