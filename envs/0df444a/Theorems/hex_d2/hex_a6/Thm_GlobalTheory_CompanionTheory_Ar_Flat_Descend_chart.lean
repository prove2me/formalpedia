-- Prove2me | Theorems.hex_d2.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_chart
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Descend.chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:04:34.799793+00:00
-- url     : https://prove2.me/theorems/d2a6fbc2-e2a3-5169-9767-1ea2aea674c8
-- title:
--   Descend: chart
-- statement:
--   The Descend construction uses the chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperModelGenericFibreCompare.lean#L329-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperModelGenericFibreCompare.lean#L329-L429

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC

theorem GlobalTheory.CompanionTheory.Ar.Flat.Descend.chart (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (O : Type) [CommRing O] [IsDomain O] [Algebra O Ω] (s : X ⟶ Spec (CommRingCat.of O))
    (X' : Scheme.{0}) [IsLocallyNoetherian X'] (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (f : X' ⟶ X)
    (i : Ω →+* Ω') (C : Type) [Field C] [Algebra O C] [Algebra C Ω'] (s' : X' ⟶ Spec (CommRingCat.of C))
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra K Ω] [IsScalarTower O K Ω]
    [Algebra K C] [IsScalarTower O K C] [IsDomain (Ω ⊗[K] C)]
    (h1 : ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)))
    (hpb : IsPullback f s' s (Spec.map (CommRingCat.ofHom (algebraMap O C))))
    (h2 : ξ' ≫ s' = Spec.map (CommRingCat.ofHom (algebraMap C Ω')))
    (hdom : Dominates ξ' ξ f i) (hg : IsCptGen ξ) (hg' : IsCptGen ξ')
    (φ : Ω ⊗[K] C →+* Ω') (hφ : ∀ a c, φ (a ⊗ₜ[K] c) = i a * algebraMap C Ω' c)
    (W : X.Opens) (hW : IsAffineOpen W) (hWZ : ∀ q ∈ W, genPt ξ ⤳ q) (hne : genPt ξ ∈ W) :
    (∀ q' : X', f q' ∈ W → genPt ξ' ⤳ q') ∧ Function.Injective φ ∧
      ∀ a' : Ω', (∀ q' : Cpt ξ', f q'.1 ∈ W → a' ∈ regAt ξ' q') → ∃ x : Ω ⊗[K] C, φ x = a' ∧
        x ∈ AddSubmonoid.closure {z : Ω ⊗[K] C | ∃ (a : Ω) (c : C),
          (∀ p : Cpt ξ, p.1 ∈ W → a ∈ regAt ξ p) ∧ z = a ⊗ₜ[K] c} := by sorry
