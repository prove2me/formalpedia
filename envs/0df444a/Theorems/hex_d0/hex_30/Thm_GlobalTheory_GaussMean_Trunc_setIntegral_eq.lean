-- Prove2me | Theorems.hex_d0.hex_30.Thm_GlobalTheory_GaussMean_Trunc_setIntegral_eq
-- name    : GlobalTheory.GaussMean.Trunc.setIntegral_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:03:14.998963+00:00
-- url     : https://prove2.me/theorems/d030b2ee-091a-45de-824f-c77cbcb4b75e
-- title:
--   Trunc: set Integral eq
-- statement:
--   The Trunc construction uses the set Integral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L97-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L97-L141

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
variable {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ r, 0 ≤ g r) (h1 : ∀ r, g r ≤ Real.exp (-r))
include hc h0 h1

theorem GlobalTheory.GaussMean.Trunc.setIntegral_eq {n : ℕ} (ε : Fin (n + 1) → Bool) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ y in {y | qEps ε y ∈ S}, prodFun g y = ∫ t in S, dens g ε t := by sorry
