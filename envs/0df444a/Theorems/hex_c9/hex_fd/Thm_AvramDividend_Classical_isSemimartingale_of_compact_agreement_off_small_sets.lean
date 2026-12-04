-- Prove2me | Theorems.hex_c9.hex_fd.Thm_AvramDividend_Classical_isSemimartingale_of_compact_agreement_off_small_sets
-- name    : AvramDividend.Classical.isSemimartingale_of_compact_agreement_off_small_sets
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:06:40.17135+00:00
-- url     : https://prove2.me/theorems/c9fd4938-7ef1-5897-8d85-733c7585476e
-- title:
--   Compact-horizon agreement off vanishing-probability sets preserves semimartingales
-- statement:
--   An adapted càdlàg process is a StochLean semimartingale if on every deterministic finite horizon it agrees with a sequence of semimartingales outside exceptional sets whose probabilities tend to zero. This is a compact-horizon form of the good-integrator closure result and supports logarithmic localisation without constructing hitting-time sequences.
-- source:
--   StochLean, ProbabilityTheory.isGoodIntegrator_of_eq_off_small_sets (definition UUID 06c43ba8-46b5-4a03-a366-285344c785c1); Protter II.7, localisation of semimartingales.

import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem AvramDividend.Classical.isSemimartingale_of_compact_agreement_off_small_sets
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : ℝ≥0 → Ω → ℝ)
    (ha : Adapted 𝓕 X) (hc : HasCadlagPaths X P)
    (hApprox : ∀ T : ℝ≥0, ∃ (Y : ℕ → ℝ≥0 → Ω → ℝ) (E : ℕ → Set Ω),
      (∀ n, IsSemimartingale (Y n) 𝓕 P) ∧
      (∀ n ω, ω ∉ E n → ∀ t ≤ T, X t ω = Y n t ω) ∧
      Tendsto (fun n => P (E n)) atTop (𝓝 0)) :
    IsSemimartingale X 𝓕 P := by sorry
