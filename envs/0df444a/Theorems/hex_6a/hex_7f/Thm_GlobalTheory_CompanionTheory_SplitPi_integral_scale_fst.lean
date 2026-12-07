-- Prove2me | Theorems.hex_6a.hex_7f.Thm_GlobalTheory_CompanionTheory_SplitPi_integral_scale_fst
-- name    : GlobalTheory.CompanionTheory.SplitPi.integral_scale_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:31:51.955065+00:00
-- url     : https://prove2.me/theorems/6a7f8954-74a2-57f2-b94d-7e1d6f3e6ae5
-- title:
--   Split Pi: integral scale fst
-- statement:
--   The Split Pi construction uses the integral scale fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitInducedRepresentationHypothesis.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitInducedRepresentationHypothesis.lean#L16-L30

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitPi
open GlobalTheory.CompanionTheory.SplitRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitPi.integral_scale_fst (χ : AddChar F Circle) {s : F} (hs : s ≠ 0) (G : F × F → ℂ) :
    ∫ u, G (s * u.1, u.2) ∂muS χ = (((modulus s : ℝ)⁻¹ : ℝ) : ℂ) * ∫ u, G u ∂muS χ := by sorry
