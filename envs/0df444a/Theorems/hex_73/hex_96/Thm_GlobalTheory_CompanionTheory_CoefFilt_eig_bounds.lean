-- Prove2me | Theorems.hex_73.hex_96.Thm_GlobalTheory_CompanionTheory_CoefFilt_eig_bounds
-- name    : GlobalTheory.CompanionTheory.CoefFilt.eig_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:30.377763+00:00
-- url     : https://prove2.me/theorems/73965df8-08e2-5694-89fc-0abfedc0e371
-- title:
--   Coef Filt: eig bounds
-- statement:
--   The Coef Filt construction uses the eig bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyFiltration.lean#L240-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyFiltration.lean#L240-L264

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_35.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeFirstStatement
import Definitions.hex_c3.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeSecondStatement
import Definitions.hex_6e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapStarMul
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_d3.hex_4f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FamilyFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefFilt
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {X : GMod n} {ι : Type} {c : ι → X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)}
  {A : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.CompanionTheory.CoefFilt.eig_bounds (hc : IsCoefFam ε X c) (hA : Formalism.REAL.inG ε A) (μ : Measure (S7.UJ ε)) {s s' : ℝ}
    (hlt : s' < s) (htop : ∀ u, u ∈ NSet ε c A μ s) (z : ℂ) (u : X.V) (hu : u ∉ NSet ε c A μ s')
    (hv : actM X.E A u - z • u ∈ NSet ε c A μ s') : s' ≤ z.re ∧ z.re < s := by sorry
