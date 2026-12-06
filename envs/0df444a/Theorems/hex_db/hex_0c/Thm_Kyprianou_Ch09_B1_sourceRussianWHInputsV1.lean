-- Prove2me | Theorems.hex_db.hex_0c.Thm_Kyprianou_Ch09_B1_sourceRussianWHInputsV1
-- name    : Kyprianou.Ch09.B1.sourceRussianWHInputsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:42:41.4264+00:00
-- url     : https://prove2.me/theorems/db0c2148-778d-522f-974e-29c6177006e9
-- title:
--   Original-measure exponential-clock supremum and drawdown laws
-- statement:
--   Let X be the actual spectrally negative source Lévy process and let e be an independent exponential time of rate q>0. Its running supremum through e and its drawdown at e are independent and measurable up to null sets. The supremum has exponential distribution of rate Φ(q), while the nonnegative drawdown has its exact distribution function in terms of the source q-scale function. This supplies the joint law for the Russian-option resolvent without changing probability measure.
-- source:
--   Kyprianou (2006), Chapter 9, original-measure Russian-option resolvent.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_81.hex_b3.Thm_Kyprianou_Ch08_StageB_p2m88_source_avram_infimum_cdf
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_43.hex_90.Thm_AvramDividend_Classical_levy_exponential_real_clock_extrema_drawdown_measurable
import Theorems.hex_39.hex_37.Thm_AvramDividend_Classical_avram_ws01e_bt_new_original_P_exp_clock_sup_drawdown_indepFun
import Theorems.hex_8e.hex_cb.Thm_AvramDividend_Classical_levy_positive_root_true_exp_clock_supremum_full_law_ws01d
import Theorems.hex_06.hex_e3.Thm_AvramDividend_Classical_avram_ws01e_bt_new_original_clock_drawdown_infimum_marginal_law
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Exponential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1

/-- All distributional inputs of the original-measure Russian resolvent
for the actual source path and the exponential observation clock. -/

theorem Kyprianou.Ch09.B1.sourceRussianWHInputsV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (q : ℝ) (W : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hV : HasSourceScaleFamily ψ V) (hVq : V q = W) (hq : 0 < q)
    (hφ : 0 < Phi ψ q)
    (hB : ∀ᵐ w ∂P, ∀ t : ℝ≥0, BddAbove ((fun s => D.X s w) '' Icc 0 t)) :
    let M := P.prod (expMeasure q)
    let S := fun u : Ω × ℝ => pathSupAt D.X (↑(u.2.toNNReal) : WithTop ℝ≥0) u.1
    let J := fun u : Ω × ℝ => S u - D.X (u.2.toNNReal) u.1
    AEMeasurable S M ∧ AEMeasurable J M ∧ IndepFun S J M ∧
      M.map S = expMeasure (Phi ψ q) ∧ (M.map J) (Iio 0) = 0 ∧
      ∀ y ≥ 0, cdf (M.map J) y = q / Phi ψ q * W y - q * ∫ s in (0 : ℝ)..y, W s := by sorry
