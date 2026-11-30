-- Prove2me | Theorems.hex_55.hex_86.Thm_GlobalTheory_CompanionTheory_HopfC_ConPr_con_lTensor
-- name    : GlobalTheory.CompanionTheory.HopfC.ConPr.con_lTensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:00:32.20466+00:00
-- url     : https://prove2.me/theorems/558676cd-4779-5dd3-99ae-7346786b2003
-- title:
--   Con Pr: con l Tensor
-- statement:
--   The Con Pr construction uses the con l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionNaturalInFaceMaps.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionNaturalInFaceMaps.lean#L14-L30

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_d2.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionNaturalInFaceMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.ConPr

theorem GlobalTheory.CompanionTheory.HopfC.ConPr.con_lTensor {R : Type} [CommRing R] {I : Type} [Finite I] (V : I → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (Ξ : (∀ i, V i) →ₗ[R] R) (φ : M →ₗ[R] M') (u : ∀ i, V i ⊗[R] M) :
    con V M' Ξ (fun i ↦ LinearMap.lTensor (V i) φ (u i)) = φ (con V M Ξ u) := by sorry
