-- Prove2me | Theorems.hex_7f.hex_2e.Thm_GlobalTheory_CrysPrism_exists_crys_prisms
-- name    : GlobalTheory.CrysPrism.exists_crys_prisms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:20:29.59064+00:00
-- url     : https://prove2.me/theorems/7f2e8d79-74a1-5371-9cb4-3622cfc2dd54
-- title:
--   Crys Prism: exists crys prisms
-- statement:
--   The Crys Prism construction uses the exists crys prisms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCrystallinePrisms.lean#L28-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCrystallinePrisms.lean#L28-L201

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_d4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerSeriesSubringEqGeneratorSetStatement
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedTwoVariableSubringSubsetGeneratorSetStatement
import Definitions.hex_94.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSdCongrStatement
import Definitions.hex_1d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobMemPPSetCongrStatement
import Definitions.hex_ad.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteDividedPowerSeriesSubringPrimeStatement
import Definitions.hex_2e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteDividedTwoVariableSubringStatement
import Definitions.hex_04.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittPowerSeriesMemDividedPowerSeriesGeStatement
import Definitions.hex_65.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEisensteinMemPrimeMulDividedPowerSeriesStatement
import Definitions.hex_a9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorShiftFrobeniusMemDividedTwoVariableGeneratStatement
import Definitions.hex_d7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialMulCoeffMemDividedPowerSeriesSubringStatement
import Definitions.hex_97.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineEvalRingHomFrobeniusTaylorStatement
import Definitions.hex_30.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallinePrisms
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism
set_option maxHeartbeats 4000000

theorem GlobalTheory.CrysPrism.exists_crys_prisms : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e), l ≠ 2 → ∀ (sh : K⟦X⟧ →+* K⟦X⟧⟦X⟧) (φ₂ : K⟦X⟧⟦X⟧ →+* K⟦X⟧⟦X⟧), (∀ (f : K⟦X⟧) (i : ℕ), (i.factorial : K⟦X⟧) * coeff i (sh f) = (PowerSeries.derivative K)^[i] f) → (∀ f : K⟦X⟧, φ₂ (PowerSeries.C f) = PowerSeries.C (frob K l f)) → (∀ f : K⟦X⟧, φ₂ (sh f) = sh (frob K l f)) → ∃ (PP S₀ : Obj l ↥(OL (ϖ.field a))) (p₀ p₁ : GlobalTheory.Prism.Hom (ϖ.prism a) PP) (δ : GlobalTheory.Prism.Hom PP S₀) (j : ZMod a → PP.A →+* K⟦X⟧⟦X⟧) (j₀ : ZMod a → S₀.A →+* K⟦X⟧), PP.I = Ideal.span {(l : PP.A)} ∧ δ.comp p₀ = δ.comp p₁ ∧ (∀ τ y, j₀ τ (δ.f y) = PowerSeries.constantCoeff (j τ y)) ∧ (∀ τ (x : (Wq l a)⟦X⟧), j τ (p₀.f x) = PowerSeries.C (toAc t K (frobS l a x) τ : K⟦X⟧) ∧ j τ (p₁.f x) = sh (toAc t K (frobS l a x) τ : K⟦X⟧)) ∧ (∀ τ y, j τ (PP.D.φ y) = φ₂ (j (τ - 1) y)) ∧ ∃ hS : ∀ τ y (i : ℕ), (X : K⟦X⟧) ^ i * ((i.factorial : K⟦X⟧) * coeff i (j τ y)) ∈ S O K e, (∀ τ y (i : ℕ), (i.factorial : K⟦X⟧) * coeff i (j τ y) ∈ S O K e) ∧ ∀ (Cr : Obj l ↥(OL (ϖ.field a))) (eC : Cr.A ≃+* Per.Acris l) (h : GlobalTheory.Prism.Hom (ainfObj (ϖ.field a)) Cr), Cr.I = Ideal.span {(l : Cr.A)} → (∀ x, eC (Cr.D.φ x) = frobC l (eC x)) → (∀ x : Ainf l, eC (h.f x) = ainfToAcris l (WittVector.frobenius x)) → ∀ g : ↥(GK (ϖ.field a)), ∃ ev : GlobalTheory.Prism.Hom PP Cr, ev.comp p₀ = h.comp (ϖ.toAinf a) ∧ ev.comp p₁ = (h.comp (ainfHom (ϖ.field a) g)).comp (ϖ.toAinf a) ∧ ∀ (y : PP.A) (r : ℕ), ∃ n₀ : ℕ, ∀ n ≥ n₀, (l : OCr l O) ^ r ∣ (1 : O) ⊗ₜ[ℤ_[l]] eC (ev.f y) - ∑ i ∈ Finset.range n, ϖ.muDiv a O g i * ϖ.iC t K fun τ => ⟨_, hS τ y i⟩ := by sorry
