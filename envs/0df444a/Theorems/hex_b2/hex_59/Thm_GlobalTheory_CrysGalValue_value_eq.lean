-- Prove2me | Theorems.hex_b2.hex_59.Thm_GlobalTheory_CrysGalValue_value_eq
-- name    : GlobalTheory.CrysGalValue.value_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:16.483141+00:00
-- url     : https://prove2.me/theorems/b259793c-b81f-5cb7-a2d2-5fb8f6b21d1d
-- title:
--   Crys Gal Value: value eq
-- statement:
--   The Crys Gal Value construction uses the value eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisMatrixEqCrystalChangeOfBasisValue.lean#L114-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisMatrixEqCrystalChangeOfBasisValue.lean#L114-L139

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Definitions.hex_57.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisMatrixEqCrystalChangeOfBasisValue
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysGalValue
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] {P : PhiMod O K l e a ι} {T : LocLat G ℚ_[l] K O}

theorem GlobalTheory.CrysGalValue.value_eq {l : ℕ} {R₀ O R S ι Q : Type} [CommRing R₀] [CommRing O] [CommRing R] [CommRing S] [Algebra O R]
    [Algebra O S] [Fintype ι] [DecidableEq ι] [Fintype Q] (E : FCrys l R₀) {P₀ P₁ PP Cr : Obj l R₀}
    (oE : O → FHom E E) (b : ι → E.M P₀) (α : GlobalTheory.Prism.Hom P₀ P₁) (σ : GlobalTheory.Prism.Hom P₁ P₁)
    (p₀ p₁ : GlobalTheory.Prism.Hom P₀ PP) (h : GlobalTheory.Prism.Hom P₁ Cr) (ev : GlobalTheory.Prism.Hom PP Cr)
    (h₀ : ev.comp p₀ = h.comp α) (h₁ : ev.comp p₁ = (h.comp σ).comp α) (c : ι → ι → Q → O)
    (y : ι → ι → Q → PP.A) (hy : ∀ j, E.tr p₁ (b j) = ∑ i, ∑ q, y i j q • (oE (c i j q)).u PP (E.tr p₀ (b i)))
    (π : R →ₐ[O] S) (ν : P₁.A → R) (ψ : Cr.A →+* S) (hν : ∀ w, π (ν w) = ψ (h.f w)) (κ : E.M P₁ →+ (ι → R))
    (hκs : ∀ (w : P₁.A) x, κ (w • x) = ν w • κ x) (hκo : ∀ (o : O) x, κ ((oE o).u _ x) = o • κ x)
    (hκb : ∀ j, κ (E.tr α (b j)) = Pi.single j 1) (i j : ι) :
    π (κ (E.tr σ (E.tr α (b j))) i) = ∑ q, c i j q • ψ (ev.f (y i j q)) := by sorry
