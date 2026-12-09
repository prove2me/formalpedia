-- Prove2me | Theorems.hex_ae.hex_4a.Thm_Renaud2019_Parisian_Bridges_reflectedPrefixComparison
-- name    : Renaud2019.Parisian.Bridges.reflectedPrefixComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:52:13.290077+00:00
-- url     : https://prove2.me/theorems/ae4a8635-6e36-5d84-9396-2bb0e9779ef4
-- title:
--   Before the next record, the reflected reserve lies between two uncontrolled reserves
-- statement:
--   The regulator is bounded by the record increment until its strict record passage. Before initially reaching the barrier it is zero.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_ca.hex_03.Thm_AvramDividend_Classical_firstUpcrossing_prethreshold_le
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_1c.hex_cc.Thm_AvramDividend_Classical_riskProcess_barrier_before_firstUpcrossing_eq_raw
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- At the diagonal barrier start, before a finite next record the regulator
lies between zero and the record height. Starting below the barrier there
are no payments before the first crossing of that barrier. -/

theorem Renaud2019.Parisian.Bridges.reflectedPrefixComparison {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (b : ℝ) :
    (∀ a ≥ 0, ∀ ω (u : ℝ≥0), (u:ℝ≥0∞) = firstUp L 0 a ω →
      ∀ t < u,
        b-a+L.X t ω ≤ riskProcess L b (barrierStrategy L b b) t ω ∧
        riskProcess L b (barrierStrategy L b b) t ω ≤ b+L.X t ω) ∧
    ∀ x ≤ b, ∀ ω (u : ℝ≥0), (u:ℝ≥0∞) = firstUp L 0 (b-x) ω →
      ∀ t < u, riskProcess L x (barrierStrategy L x b) t ω = x+L.X t ω := by sorry
