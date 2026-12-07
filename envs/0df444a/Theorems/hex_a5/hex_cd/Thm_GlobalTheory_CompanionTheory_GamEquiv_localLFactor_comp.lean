-- Prove2me | Theorems.hex_a5.hex_cd.Thm_GlobalTheory_CompanionTheory_GamEquiv_localLFactor_comp
-- name    : GlobalTheory.CompanionTheory.GamEquiv.localLFactor_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:29.601481+00:00
-- url     : https://prove2.me/theorems/a5cdf5a2-1319-5d60-bad4-483355d6f87b
-- title:
--   Gam Equiv: local LFactor comp
-- statement:
--   The Gam Equiv construction uses the local LFactor comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GammaFactorTransportRingEquiv.lean#L200-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GammaFactorTransportRingEquiv.lean#L200-L207

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel Topology NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GamEquiv
variable {F F' : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable (φ : F ≃+* F') (h1 : Continuous φ) (h2 : Continuous φ.symm)
include h1 h2
variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace F'] [BorelSpace F']

theorem GlobalTheory.CompanionTheory.GamEquiv.localLFactor_comp (μ : F'ˣ →* ℂˣ) (s : ℂ) :
    localLFactor (μ.comp (um φ)) s = localLFactor μ s := by sorry
