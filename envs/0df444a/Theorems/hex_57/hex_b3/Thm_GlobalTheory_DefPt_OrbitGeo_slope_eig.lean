-- Prove2me | Theorems.hex_57.hex_b3.Thm_GlobalTheory_DefPt_OrbitGeo_slope_eig
-- name    : GlobalTheory.DefPt.OrbitGeo.slope_eig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:34:40.797816+00:00
-- url     : https://prove2.me/theorems/57b31687-e213-5732-b16e-4c969b73613b
-- title:
--   Orbit Geo: slope eig
-- statement:
--   The Orbit Geo construction uses the slope eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMoveEigenlatticeSlopeDefinite.lean#L229-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMoveEigenlatticeSlopeDefinite.lean#L229-L311

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOrbitProjectorEigen
import Definitions.hex_22.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIndepRangeInc
import Definitions.hex_0a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspOnRestrict
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionPreservesIntegralCuspForms
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenImmersionOfSection
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMoveEigenlatticeSlopeDefinite
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.OrbitGeo
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical

theorem GlobalTheory.DefPt.OrbitGeo.slope_eig {K V G C : Type} [Field K] [NumberField K] [IsTotallyComplex K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Group G] [Fintype G] [Fintype C] [Nonempty C] [MulAction G C]
    (e : C → V →ₗ[K] V) (ρ : Representation K G V) (χ : G →* Kˣ) (Nv : (K →+* ℂ) → V → ℝ)
    (M₀ M : Submodule (𝓞 K) V) (ι : C → Type) [∀ o, Fintype (ι o)] [∀ o, DecidableEq (ι o)] [∀ o, Nonempty (ι o)]
    (Y : ∀ o, (K →+* ℂ) → Matrix (ι o) (ι o) ℂ) (L : ∀ o, Submodule (𝓞 K) (ι o → K))
    (φ : ∀ o, (ι o → K) →ₗ[K] V) (s : ℝ)
    (hfree : ∀ (g : G) (Z : C), g • Z = Z → g = 1) (h₁ : ∀ Z v, e Z (e Z v) = e Z v)
    (h₂ : ∀ Z Z' v, Z ≠ Z' → e Z (e Z' v) = 0) (h₃ : ∀ v, ∑ Z, e Z v = v)
    (h₄ : ∀ g Z v, ρ g (e Z v) = e (g • Z) (ρ g v)) (hG : HasGram Nv) (hM₀ : M₀.FG)
    (hM : ∀ v, v ∈ M ↔ v ∈ M₀ ∧ ∀ g, ρ g v = (χ g : K) • v) (hρ : ∀ g, ∀ v ∈ M₀, ρ g v ∈ M₀)
    (hY : ∀ o σ, (Y o σ).det ≠ 0) (hL : ∀ o, Submodule.IsLattice K (L o)) (hφ : ∀ o, Function.Injective (φ o))
    (hr : ∀ o v, v ∈ LinearMap.range (φ o) ↔ e o v = v) (hφL : ∀ o, ∀ x ∈ L o, φ o x ∈ M₀)
    (hN₀ : ∀ σ v, 0 ≤ Nv σ v)
    (hN : ∀ σ v (B : ℝ), (∀ Z, ∃ (g : G) (o : C) (x : ι o → K) (u : K), Z = g • o ∧ ‖σ u‖ = 1 ∧
      e Z v = u • ρ g (φ o x) ∧ matNorm (Y o) σ x ≤ B) → Nv σ v ≤ B)
    (hs : ∀ o, s ≤ slope_sq (matNorm (Y o)) (L o)) : M ≠ ⊥ ∧ s ≤ slope_sq Nv M := by sorry
