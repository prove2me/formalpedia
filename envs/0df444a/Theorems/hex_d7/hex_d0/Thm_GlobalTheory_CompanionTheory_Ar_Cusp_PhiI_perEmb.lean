-- Prove2me | Theorems.hex_d7.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhiI_perEmb
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PhiI.perEmb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:55:29.496021+00:00
-- url     : https://prove2.me/theorems/d7d0bb10-2f9d-5f6f-b7fd-de6eff315640
-- title:
--   Phi I: per Emb
-- statement:
--   The Phi I construction uses the per Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetCuspFramePlurisubharmonic.lean#L76-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetCuspFramePlurisubharmonic.lean#L76-L151

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_ad.hex_19.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicFamilySmoothEntriesStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocal
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_b9.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentPolynomialInActionStatement
import Definitions.hex_8c.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicQuotientStructureStatement
import Definitions.hex_14.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicLocalQuotientMapStatement
import Definitions.hex_88.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientFamilyEigenFrameStatement
import Definitions.hex_42.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicSpanCoefficientsStatement
import Definitions.hex_53.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsExtendLinearIndependentOfSpanStatement
import Definitions.hex_69.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetPosIffLinearIndependentStatement
import Definitions.hex_e3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetCuspFramePlurisubharmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PhiI
open ReciprocityTheory.AnForm.A (IsPsh)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PhiI.perEmb {U W : Set (Fin n → ℂ)} {R : (Fin n → ℂ) → RiemLat E g Λ} (hHol : IsHolFam U R)
    {g' : ℕ} {Λ' : Type} [AddCommGroup Λ'] [Module (𝓞 E) Λ'] (hW : IsOpen W) (hWU : W ⊆ U) {t₀ : Fin n → ℂ} (ht₀ : t₀ ∈ W)
    {R' : (Fin n → ℂ) → RiemLat E g' Λ'} (hR' : IsHolFam W R')
    {q : (Fin n → ℂ) → (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)} (hq : ∀ x, DifferentiableOn ℂ (fun t => q t x) W)
    {I : Submodule (𝓞 E) Λ} (hker : ∀ t ∈ W, LinearMap.ker (q t) = Submodule.span ℂ ((R t).P '' I))
    (hcomp : ∀ t ∈ W, ∀ y z, (∀ u ∈ I, (R t).ip ((R t).P u) y = 0) → (R' t).ip (q t y) (q t z) = (R t).ip y z)
    (hiso : ∀ t ∈ U, IsIsoSub (R t).form I) (s : 𝓞 E →+* ℂ) {r : ℕ} {v : Fin r → Λ} (hv : IsNzFamily I r v)
    {m : ℕ} {b : Fin m → (Fin n → ℂ) → Fin g → ℂ} (hb : ∀ i, DifferentiableOn ℂ (b i) U)
    (hbl : ∀ t ∈ U, LinearIndependent ℂ fun i => b i t)
    (hbs : ∀ t ∈ U, Submodule.span ℂ (Set.range fun i => b i t) = eigSp (R t).B s) :
    ∃ V : Set (Fin n → ℂ), IsOpen V ∧ t₀ ∈ V ∧ V ⊆ W ∧
      IsPsh V (fun t => Real.log ((R t).gram fun i => b i t).det.re -
        Real.log ((R t).gram fun a => eigComp (R t).B s ((R t).P (v a))).det.re) := by sorry
