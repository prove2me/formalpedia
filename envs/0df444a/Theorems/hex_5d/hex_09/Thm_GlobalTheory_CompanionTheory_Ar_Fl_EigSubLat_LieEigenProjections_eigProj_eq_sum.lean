-- Prove2me | Theorems.hex_5d.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Fl_EigSubLat_LieEigenProjections_eigProj_eq_sum
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat.LieEigenProjections.eigProj_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:44:26.523636+00:00
-- url     : https://prove2.me/theorems/5d092bde-d9df-5145-9dbf-767f007a8dc2
-- title:
--   Lie Eigen Projections: eig Proj eq sum
-- statement:
--   The Lie Eigen Projections construction uses the eig Proj eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenLocalBasisLogNorm.lean#L38-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenLocalBasisLogNorm.lean#L38-L71

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_60.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBasisTraceLogNormStatement
import Definitions.hex_25.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenLocalBasisLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat
open GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat.LieEigenProjections
variable {E K U : Type} [Field E] [NumberField E] [Field K] [AddCommGroup U] [Module K U]

theorem GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat.LieEigenProjections.eigProj_eq_sum [CharZero K] (hcard : Nat.card (E →+* K) = Module.finrank ℚ E)
    (ρ : 𝓞 E →+* Module.End K U) (σ : E →+* K) (r : 𝓞 E) {f : ℕ} (b : Fin f → 𝓞 E) (b' : Fin f → E)
    (hb : ∀ σ' : E →+* K, σ (r : E) = σ' (r : E) →
      (σ = σ' → ∑ k, σ (b' k) * σ' (b k : E) = 1) ∧ (σ ≠ σ' → ∑ k, σ (b' k) * σ' (b k : E) = 0))
    {u : U} (hu : ρ r u = σ (r : E) • u) :
    HT.eigProj ρ σ u = ∑ k, σ (b' k) • ρ (b k) u := by sorry
