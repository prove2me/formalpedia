-- Prove2me | Theorems.hex_b6.hex_22.Thm_GlobalTheory_CompanionTheory_EisDens_lintegral_le_of_minor
-- name    : GlobalTheory.CompanionTheory.EisDens.lintegral_le_of_minor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:06:30.378991+00:00
-- url     : https://prove2.me/theorems/b6226beb-8071-5682-b0e1-3de7fbf45995
-- title:
--   Eis Dens: lintegral le of minor
-- statement:
--   The Eis Dens construction uses the lintegral le of minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L152-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L152-L186

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDens

theorem GlobalTheory.CompanionTheory.EisDens.lintegral_le_of_minor {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    [IsFiniteMeasureOnCompacts ν] (b : X → ℝ) (hb : Continuous b) (hb0 : ∀ z, 0 ≤ b z) (M : ℝ)
    (hM : ∀ c : X → ℝ, Continuous c → HasCompactSupport c → (∀ z, 0 ≤ c z) → (∀ z, c z ≤ b z) →
      ∫ z, c z ∂ν ≤ M) :
    ∫⁻ z, ENNReal.ofReal (b z) ∂ν ≤ ENNReal.ofReal M := by sorry
