-- Prove2me | Theorems.hex_c2.hex_99.Thm_AvramDividend_Classical_postPaymentReserve_stochasticIntegral_sub_dividend_stieltjes
-- name    : AvramDividend.Classical.postPaymentReserve_stochasticIntegral_sub_dividend_stieltjes
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:08:25.175256+00:00
-- url     : https://prove2.me/theorems/c299de2d-2d4e-410a-b57c-e258c604935c
-- title:
--   Controlled reserve stochastic integral splits into source integral minus pathwise dividend Stieltjes integral
-- statement:
--   The right-limit dividend process is an adapted càdlàg finite-variation process and therefore a StochLean semimartingale. The controlled reserve is the difference of the uncontrolled reserve and this dividend process. The imported integrator-subtraction theorem splits its stochastic integral on a common full-measure event. The imported finite-variation agreement theorem identifies the dividend integral pathwise with its Stieltjes integral. The original post-payment dividend variation theorem supplies the needed pathwise finite variation for every sample. This is the positive-time Stieltjes term of the controlled reserve Itô identity; the initial payment is accounted for separately by the initial reserve value, and identification with Avram's real-line dividendMeasure remains a separate obligation.
-- source:
--   Avram, Palmowski and Pistorius (2007), Proposition 4(i); StochLean integrator subtraction db984a9d-aa50-4f3f-9fc5-971d9e3b6b7f and finite-variation Stieltjes agreement 168145ea-d268-5ca1-9a9e-1455cfa91d8a; Avram postpayment dividend variation af0179e3-45d9-4b0c-8e4d-0daa98a175a7.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_7b.hex_10.Def_StochLean_Analysis_PathVariation_StieltjesIntegral_F000
import Definitions.hex_52.hex_1d.Def_StochLean_Probability_Process_Semimartingale_StochasticIntegral_F000
open MeasureTheory ProbabilityTheory Filter Set StochLean
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem AvramDividend.Classical.postPaymentReserve_stochasticIntegral_sub_dividend_stieltjes
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy F D)
    (hF : F.rightCont.IsUsual P)
    (hX : IsSemimartingale X.X F.rightCont P)
    (H : ℝ≥0 → Ω → ℝ) (ha : Adapted F.rightCont H) (hr : HasCagladPaths H P) :
    ∃ (hY : IsSemimartingale (fun t ω => x + X.X t ω) F.rightCont P)
      (hU : IsSemimartingale (fun t ω => x + X.X t ω - rightLimit D t ω)
        F.rightCont P),
      ∀ᵐ ω ∂P,
        ∃ (hv : LocallyBoundedVariationOn (fun t => rightLimit D t ω) univ)
          (hc : IsCadlagPath (fun t => rightLimit D t ω)),
          ∀ t, hU.stochasticIntegral hF ha hr t ω =
            hY.stochasticIntegral hF ha hr t ω -
              pathStieltjesIntegral (fun s => rightLimit D s ω) hv hc.1 (H · ω) t := by sorry
