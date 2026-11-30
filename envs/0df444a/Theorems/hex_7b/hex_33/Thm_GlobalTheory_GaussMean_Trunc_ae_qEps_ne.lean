-- Prove2me | Theorems.hex_7b.hex_33.Thm_GlobalTheory_GaussMean_Trunc_ae_qEps_ne
-- name    : GlobalTheory.GaussMean.Trunc.ae_qEps_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:47:14.855538+00:00
-- url     : https://prove2.me/theorems/7b334d07-9dd7-539a-8e0e-478fb66d28ca
-- title:
--   Trunc: ae q Eps ne
-- statement:
--   The Trunc construction uses the ae q Eps ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L145-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L145-L156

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

theorem GlobalTheory.GaussMean.Trunc.ae_qEps_ne : ∀ {n : ℕ} (ε : Fin n → Bool) {t : ℝ}, t ≠ 0 → ∀ᵐ y : Fin n → ℂ, qEps ε y ≠ t
  := by sorry
