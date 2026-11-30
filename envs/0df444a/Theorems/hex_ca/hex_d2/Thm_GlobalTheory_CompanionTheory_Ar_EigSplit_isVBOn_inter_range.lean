-- Prove2me | Theorems.hex_ca.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_isVBOn_inter_range
-- name    : GlobalTheory.CompanionTheory.Ar.EigSplit.isVBOn_inter_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:34:17.416929+00:00
-- url     : https://prove2.me/theorems/cad2f830-3d9b-47da-9093-e955f1f23892
-- title:
--   Eig Split: is VBOn inter range
-- statement:
--   The Eig Split construction uses the is VBOn inter range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeEigenVectorBundle.lean#L157-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeEigenVectorBundle.lean#L157-L206

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigSplit
open Module NumberField
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.EigSplit.isVBOn_inter_range (L : Lat ξ E) (T : Set (Cpt ξ)) (g : ℕ) (e : E →ₗ[Ω] E) (he : e ∘ₗ e = e)
    (hVB : L.IsVBOn T g ⊤) (hs : ∀ p ∈ T, ∀ v ∈ L p, e v ∈ L p) :
    (L.inter (LinearMap.range e)).IsVBOn T (finrank Ω (LinearMap.range e)) (LinearMap.range e) := by sorry
