-- Prove2me | Theorems.hex_63.hex_af.Thm_Renaud2019_Parisian_Bridges_barrierCashInLevels
-- name    : Renaud2019.Parisian.Bridges.barrierCashInLevels
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:35:34.423921+00:00
-- url     : https://prove2.me/theorems/63afd310-f430-59f7-8e1f-27f53589ecdf
-- title:
--   Actual barrier cash is the integral of a decreasing expected record weight
-- statement:
--   Use the pathwise inverse Stieltjes representation, joint measurability and Tonelli, then apply occupation-discount order.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e9.hex_9b.Thm_Renaud2019_Parisian_Bridges_recordCashInverseIntegral
import Theorems.hex_a0.hex_1b.Thm_Renaud2019_Parisian_Bridges_recordClockJointMeasurable
import Theorems.hex_72.hex_43.Thm_Renaud2019_Parisian_Bridges_occupationCashMeasurable
import Theorems.hex_39.hex_bb.Thm_Renaud2019_Parisian_Bridges_occupationDiscountOrder
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.barrierCashInLevels {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q x b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hxb : x ≤ b)
    (hP : IsParisianPolicy L x (barrierStrategy L x b)) :
    let K (y : ℝ) := ∫⁻ ω,
      let T := firstUp L 0 y ω
      if T < ⊤ then ENNReal.ofReal
        (Real.exp (-q*T.toReal-p*(negativeOccupation
          (riskProcess L x (barrierStrategy L x b)) T.toNNReal ω).toReal))
      else 0 ∂P
    AntitoneOn K (Ici 0) ∧ occupationPolicyValue L p q x (barrierStrategy L x b) =
      ∫⁻ y in Ioi (0 : ℝ), K (b-x+y) := by sorry
