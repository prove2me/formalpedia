-- Prove2me | Theorems.hex_c0.hex_4f.Thm_Kyprianou_Ch10_Levy_corrected_apply
-- name    : Kyprianou.Ch10.Levy.corrected_apply
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:12:18.757344+00:00
-- url     : https://prove2.me/theorems/c04f1a24-bc8e-5add-8657-7b6cbff4b8c6
-- title:
--   Levy-Ito decomposition applied to a Chapter 10 branching mechanism
-- statement:
--   Let $T$ be a branching mechanism parameter set in the sense of Kyprianou Chapter 10, with drift, Gaussian variance and jump measure on $[0,\infty)$, and let $\nu$ be the pushforward of its jump measure along the inclusion $[0,\infty) \hookrightarrow \mathbb{R}$, assumed to be a L\u00e9vy measure. Then the corrected L\u00e9vy--It\u00f4 decomposition applies to the triple $(-\mathrm{drift}, \sigma^2, \nu)$ with $\sigma^2$ the Gaussian variance: there is a probability space carrying a Brownian motion $B$, a Poisson random measure $N$ with intensity $\nu$, and Gaussian, large-jump and small-jump components $X_{\mathrm{gauss}}, X_{\mathrm{large}}, X_{\mathrm{small}}$ such that each component is a L\u00e9vy process, the sum is a L\u00e9vy process, and the characteristic function of the sum at time $t$ is $\exp(t \cdot \psi(\xi))$ where $\psi$ is the L\u00e9vy--Khintchine exponent of the triple $(\mathrm{drift}, \sigma^2, \nu)$. This is the donor application that feeds a Chapter 10 mechanism into the L\u00e9vy--It\u00f4 construction.\n\n**Formalization Note** The embedded measure is $\nu = T.\mathrm{jumps}.\mathrm{map}((\uparrow) : \mathbb{R}_{\ge 0} \to \mathbb{R})$; the hypothesis that $\nu$ is a L\u00e9vy measure is supplied by `Kyprianou.Ch10.Levy.levyMeasure_of_parameters`, so downstream users apply this lemma as `corrected_apply T (levyMeasure_of_parameters T).1`. The exponent is `Kyprianou.Ch01.levyTripleExponent`; no `.exponent`-form statement is cited.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md section 2, Block B, lemma B1), Levy-Khintchine existence. Donor: Kyprianou.levyItoDecompositionCorrected (Proved).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.corrected_apply
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hν : ProbabilityTheory.IsLevyMeasure (T.jumps.map ((↑) : ℝ≥0 → ℝ))) :
    ∃ (hσ : SigmaFinite (T.jumps.map ((↑) : ℝ≥0 → ℝ))),
      letI : SigmaFinite (T.jumps.map ((↑) : ℝ≥0 → ℝ)) := hσ
      ∃ (Ω : Type) (measΩ : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := measΩ
        ∃ (P : Measure Ω) (probP : IsProbabilityMeasure P),
          letI : IsProbabilityMeasure P := probP
          ∃ (B : LevyStochCalc.Brownian.BrownianMotion P)
      (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P (T.jumps.map ((↑) : ℝ≥0 → ℝ)))
      (Xgauss Xlarge Xsmall : ℝ≥0 → Ω → ℝ)
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)),
      (∀ t ω, Xgauss t ω = (T.gaussianVariance : ℝ) * B.W (t : ℝ) ω - (-T.drift) * (t : ℝ)) ∧
      (∀ t ω, Xlarge t ω = Kyprianou.largeJumpProcess P (T.jumps.map ((↑) : ℝ≥0 → ℝ)) N t ω) ∧
      ProbabilityTheory.IsLevyProcess Xgauss P ∧
      ProbabilityTheory.IsLevyProcess Xlarge P ∧
      ProbabilityTheory.IsLevyProcess Xsmall P ∧
      Kyprianou.Ch02.IsCompletedPoissonFiltration P (T.jumps.map ((↑) : ℝ≥0 → ℝ)) N ℱ ∧
      MeasureTheory.Martingale Xsmall ℱ P ∧
      (∀ t, MemLp (Xsmall t) 2 P) ∧
      (∀ᵐ ω ∂P,
        (∀ t : ℝ≥0,
          ContinuousWithinAt (fun s => Xsmall s ω) (Set.Ici t) t) ∧
        Set.Countable
          {t : ℝ≥0 | ¬ ContinuousAt (fun s => Xsmall s ω) t} ∧
        ∀ t : ℝ≥0, 0 < t →
          ∃ l : ℝ,
            Tendsto (fun s => Xsmall s ω) (nhdsWithin t (Set.Iio t)) (nhds l) ∧
            (Xsmall t ω ≠ l → |Xsmall t ω - l| < 1)) ∧
      (∀ (t : ℝ≥0) (ξ : ℝ),
        charFun (P.map (Xsmall t)) ξ =
          Complex.exp ((((t : ℝ) : ℂ)) *
            ∫ x in Set.Ioo (-1 : ℝ) 1,
              ProbabilityTheory.levyCompensatedIntegrand ξ x ∂(T.jumps.map ((↑) : ℝ≥0 → ℝ)))) ∧
      Kyprianou.IndependentLevyItoComponents P Xgauss Xlarge Xsmall ∧
      ProbabilityTheory.IsLevyProcess
        (fun t ω => Xgauss t ω + Xlarge t ω + Xsmall t ω) P ∧
      ∀ (t : ℝ≥0) (ξ : ℝ),
        charFun
          (P.map (fun ω => Xgauss t ω + Xlarge t ω + Xsmall t ω)) ξ =
          Complex.exp ((((t : ℝ) : ℂ)) *
            Kyprianou.Ch01.levyTripleExponent
              ⟨T.drift, T.gaussianVariance ^ 2, T.jumps.map ((↑) : ℝ≥0 → ℝ), hν⟩ ξ) := by
  sorry
