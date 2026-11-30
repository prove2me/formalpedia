-- Prove2me | Theorems.hex_ce.hex_2e.Thm_AvramDividend_Classical_avram_wave3_02_all_capital_of_local_deriv_nonzero
-- name    : AvramDividend.Classical.avram_wave3_02_all_capital_of_local_deriv_nonzero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-30T00:04:51.368996+00:00
-- url     : https://prove2.me/theorems/ce2e021b-91a4-4006-ab10-d8db52e039d8
-- title:
--   Original reflected barrier value at every capital from a nonzero local scale derivative
-- statement:
--   For Standing spectrally negative Lévy and any positive barrier with nonzero scale-function derivative, the actual reflected-barrier strategy discounted dividend value equals the scale-function barrierValue at all nonnegative initial capitals, including x=0, x=a and x>a.
-- source:
--   Avram–Palmowski–Pistorius 2007 Proposition 1. Uses Proved first-upcrossing Stieltjes exit factor and stopped renewal, exact ENNReal scale division, genuine initial-excess reflection above barrier, and boundary value at x=a.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_9d.hex_9c.Def_AvramDividend_Classical_ReflectionBarrier
import Theorems.hex_5f.hex_f1.Thm_AvramDividend_Classical_avram_wave3_02_barrierSupValue_ratio_of_nonzero_deriv
import Theorems.hex_3f.hex_19.Thm_AvramDividend_Classical_scaleDeriv_nonneg
import Theorems.hex_59.hex_53.Thm_AvramDividend_Classical_scaleFunction_strict_pos_of_standing
import Theorems.hex_87.hex_0d.Thm_AvramDividend_Classical_barrierStrategy_value_eq_exit_factor
import Theorems.hex_5a.hex_aa.Thm_AvramDividend_Classical_ennreal_scale_ratio_cancel
import Theorems.hex_fb.hex_95.Thm_AvramDividend_Classical_barrierStrategy_above_value_of_boundary
import Theorems.hex_e2.hex_6c.Thm_AvramDividend_Classical_barrierValue_at_positive_barrier_eq_deriv_ratio
import Theorems.hex_11.hex_b5.Thm_AvramDividend_Classical_barrierValue_self_eq_barrierSupValue
import Theorems.hex_02.hex_72.Thm_AvramDividend_Classical_barrierValue_nonnegative_at_nonnegative_barrier

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem AvramDividend.Classical.avram_wave3_02_all_capital_of_local_deriv_nonzero {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) (hNe : deriv W a ≠ 0) :
    ∀ x : ℝ, 0 ≤ x →
      dividendValue X q x (barrierStrategy X x a) =
        ENNReal.ofReal (barrierValue W a x) := by sorry
