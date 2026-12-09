-- Prove2me | Theorems.hex_8b.hex_a4.Thm_Renaud2019_Parisian_Bridges_aboveBarrierCashSplit
-- name    : Renaud2019.Parisian.Bridges.aboveBarrierCashSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:17:50.993892+00:00
-- url     : https://prove2.me/theorems/8ba4baa9-87df-5527-97bf-dc293a36a7ad
-- title:
--   Above-barrier reserve adds exactly the immediate dividend
-- statement:
--   The subsequent reserve and occupation clock agree with those at the diagonal start. The difference of the dividend measures is the initial atom.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_19.hex_6b.Thm_Renaud2019_Parisian_Bridges_initialShiftStieltjes
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An initial reserve at or above the barrier adds exactly the immediate
funded cash, while the subsequent occupation clock and cash are unchanged. -/

theorem Renaud2019.Parisian.Bridges.aboveBarrierCashSplit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q b x : ℝ) (hbx : b ≤ x)
    (hx : IsDividendStrategy 𝓕 (barrierStrategy L x b))
    (hb : IsDividendStrategy 𝓕 (barrierStrategy L b b)) :
    occupationPolicyValue L p q x (barrierStrategy L x b) =
      ENNReal.ofReal (x-b) + occupationPolicyValue L p q b (barrierStrategy L b b) := by sorry
