-- Prove2me | Theorems.hex_62.hex_0c.Thm_GlobalTheory_GaussMean_Density_hasDerivAt_cdf_succ
-- name    : GlobalTheory.GaussMean.Density.hasDerivAt_cdf_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:06:22.3558+00:00
-- url     : https://prove2.me/theorems/620cf96d-68e7-5e8a-baed-a6bada1d47a7
-- title:
--   Density: has Deriv At cdf succ
-- statement:
--   The Density construction uses the has Deriv At cdf succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L177-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L177-L182

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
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
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Density

theorem GlobalTheory.GaussMean.Density.hasDerivAt_cdf_succ {n : ℕ} (ε : Fin (n + 1) → Bool) (a : Fin (n + 1)) {t : ℝ}
    (hc : ContinuousAt (cdf fun i => ε (a.succAbove i)) t) :
    HasDerivAt (cdf ε) (Real.pi * (sgn ℝ (ε a) * (cdf (fun i => ε (a.succAbove i)) t -
      expAvg (cdf fun i => ε (a.succAbove i)) (sgn ℝ (ε a)) t))) t := by sorry
