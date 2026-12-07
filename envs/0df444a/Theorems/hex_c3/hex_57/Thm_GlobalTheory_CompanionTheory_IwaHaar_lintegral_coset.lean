-- Prove2me | Theorems.hex_c3.hex_57.Thm_GlobalTheory_CompanionTheory_IwaHaar_lintegral_coset
-- name    : GlobalTheory.CompanionTheory.IwaHaar.lintegral_coset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:24.362489+00:00
-- url     : https://prove2.me/theorems/c357db68-605b-56fb-b848-94db9ed890d5
-- title:
--   Iwa Haar: lintegral coset
-- statement:
--   The Iwa Haar construction uses the lintegral coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaHaarMeasureDecomposition.lean#L30-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaHaarMeasureDecomposition.lean#L30-L57

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaHaar
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.CompanionTheory.IwaHaar.lintegral_coset (K : Subgroup G) (hK : IsOpen (K : Set G)) (μ : Measure G)
    {Q : G → ENNReal} (hQ : ∀ g, ∀ k ∈ K, Q (g * k) = Q g) :
    ∫⁻ g, Q g ∂μ = ∑' c : G ⧸ K, Q c.out * μ {h | (c.out)⁻¹ * h ∈ K} := by sorry
