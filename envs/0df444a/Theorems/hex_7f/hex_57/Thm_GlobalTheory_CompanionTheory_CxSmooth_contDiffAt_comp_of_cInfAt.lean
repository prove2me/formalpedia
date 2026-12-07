-- Prove2me | Theorems.hex_7f.hex_57.Thm_GlobalTheory_CompanionTheory_CxSmooth_contDiffAt_comp_of_cInfAt
-- name    : GlobalTheory.CompanionTheory.CxSmooth.contDiffAt_comp_of_cInfAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:23:05.643039+00:00
-- url     : https://prove2.me/theorems/7f57d158-486d-588a-80c3-0ecb51648059
-- title:
--   Cx Smooth: cont Diff At comp of c Inf At
-- statement:
--   The Cx Smooth construction uses the cont Diff At comp of c Inf At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicSectionSmoothComposition.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicSectionSmoothComposition.lean#L55-L68

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_c5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapPrBPtMP
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_75.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicSectionSmoothComposition
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GlobalTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CxSmooth

theorem GlobalTheory.CompanionTheory.CxSmooth.contDiffAt_comp_of_cInfAt : ∀ {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {ι : Type} [Fintype ι]
  {T : Set (ι → ℂ)} {s : (ι → ℂ) → CxPts p σ} {f : CxPts p σ → ℝ} {z₀ : ι → ℂ}, IsOpen T → ContinuousOn s T →
  (∀ (W : Y.Opens) (g : Γ(Y, W)), DifferentiableOn ℂ (CxPts.ev p σ W g ∘ s) (T ∩ s ⁻¹' ptsIn p σ W)) →
  z₀ ∈ T → CInfAt f (s z₀) → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ s) z₀ := by sorry
