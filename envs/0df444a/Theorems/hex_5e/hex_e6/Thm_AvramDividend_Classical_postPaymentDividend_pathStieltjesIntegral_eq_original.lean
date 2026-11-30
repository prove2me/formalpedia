-- Prove2me | Theorems.hex_5e.hex_e6.Thm_AvramDividend_Classical_postPaymentDividend_pathStieltjesIntegral_eq_original
-- name    : AvramDividend.Classical.postPaymentDividend_pathStieltjesIntegral_eq_original
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:39:23.012154+00:00
-- url     : https://prove2.me/theorems/5ee6a4e6-f27f-4ef8-b92b-0bb1ad53abe4
-- title:
--   Original dividend path Stieltjes integral equals initial payment plus real-time dividend integral
-- statement:
--   Restrict the previously identified pushforward Stieltjes measure to the interval (0,t]. Restriction commutes with the measurable real-time inclusion, and its preimage is precisely (0,t] in nonnegative time. The integral transport formula identifies the positive variation integral with the original dividend measure integral. The negative variation measure is zero. The source definition retains the initial value term separately, so the identity explicitly includes f(0) times the initial right-limit dividend.
-- source:
--   StochLean pathStieltjesIntegral definition; original dividend measure component bridge 8120b64b-5ae3-5bf4-9188-c6f9e9f4de3f.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_7b.hex_10.Def_StochLean_Analysis_PathVariation_StieltjesIntegral_F000
open MeasureTheory Filter Set StochLean
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem AvramDividend.Classical.postPaymentDividend_pathStieltjesIntegral_eq_original
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy F D) (ω : Ω)
    (f : ℝ → ℝ) (hf : Measurable f) (t : ℝ≥0)
    (hv : LocallyBoundedVariationOn (fun s => rightLimit D s ω) univ)
    (hr : ∀ s : ℝ≥0, ContinuousWithinAt (fun u => rightLimit D u ω) (Ici s) s) :
    pathStieltjesIntegral (fun s => rightLimit D s ω) hv hr
      (fun s => f (s : ℝ)) t =
      f 0 * rightLimit D 0 ω + ∫ r in Ioc (0 : ℝ) (t : ℝ), f r ∂dividendMeasure D ω := by sorry
