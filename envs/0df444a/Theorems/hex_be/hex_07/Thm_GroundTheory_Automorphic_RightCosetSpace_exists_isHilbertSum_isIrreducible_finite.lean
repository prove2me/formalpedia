-- Prove2me | Theorems.hex_be.hex_07.Thm_GroundTheory_Automorphic_RightCosetSpace_exists_isHilbertSum_isIrreducible_finite
-- name    : GroundTheory.Automorphic.RightCosetSpace.exists_isHilbertSum_isIrreducible_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:19.338932+00:00
-- url     : https://prove2.me/theorems/be078626-1c20-576d-b78c-4f36d614bdd7
-- title:
--   Right Coset Space: exists is Hilbert Sum is Irreducible finite
-- statement:
--   The Right Coset Space construction uses the exists is Hilbert Sum is Irreducible finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DiscreteDecomposition.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DiscreteDecomposition.lean#L20-L33

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_7e.hex_d8.Def_GroundTheory_AutomorphicForms_DiscreteDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.exists_isHilbertSum_isIrreducible_finite :
    ∃ s : Set (Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))),
      ∃ _ : ∀ V : s, CompleteSpace (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))),
      ∃ hinv : ∀ V : s, (rightRegularRep Γ μ).IsInvariant V,
      IsHilbertSum ℂ (fun V : s => (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))))
        (fun V => (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))).subtypeₗᵢ) ∧
      (∀ V : s, ((rightRegularRep Γ μ).restrict V (hinv V)).IsIrreducible) ∧
      ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (σ : UnitaryRep G K), σ.IsIrreducible →
          {V : s | ((rightRegularRep Γ μ).restrict V (hinv V)).IsEquivalent σ}.Finite := by sorry
