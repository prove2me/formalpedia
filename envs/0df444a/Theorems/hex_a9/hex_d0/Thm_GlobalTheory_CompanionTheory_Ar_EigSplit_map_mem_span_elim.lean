-- Prove2me | Theorems.hex_a9.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_map_mem_span_elim
-- name    : GlobalTheory.CompanionTheory.Ar.EigSplit.map_mem_span_elim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:34:16.636808+00:00
-- url     : https://prove2.me/theorems/a9d0e4eb-8e8d-44b3-b3b6-6b07b4e21f91
-- title:
--   Eig Split: map mem span elim
-- statement:
--   The Eig Split construction uses the map mem span elim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeEigenVectorBundle.lean#L145-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeEigenVectorBundle.lean#L145-L155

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

theorem GlobalTheory.CompanionTheory.Ar.EigSplit.map_mem_span_elim {S : Type} [Semiring S] [Module S E] (e : E →ₗ[S] E) {J J' : Type}
    (f : J → E) (f' : J' → E) (hf : ∀ i, e (f i) = f i) (hf' : ∀ i, e (f' i) = 0) {w : E}
    (hw : w ∈ Submodule.span S (Set.range (Sum.elim f f'))) : e w ∈ Submodule.span S (Set.range f) := by sorry
