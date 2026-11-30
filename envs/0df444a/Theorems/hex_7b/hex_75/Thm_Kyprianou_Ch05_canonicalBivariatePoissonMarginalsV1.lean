-- Prove2me | Theorems.hex_7b.hex_75.Thm_Kyprianou_Ch05_canonicalBivariatePoissonMarginalsV1
-- name    : Kyprianou.Ch05.canonicalBivariatePoissonMarginalsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:32:07.626685+00:00
-- url     : https://prove2.me/theorems/7b753f70-1ce7-46db-a6e1-c9da5095eadc
-- title:
--   Canonical common Poisson bivariate marginal laws
-- statement:
--   For a killed bivariate subordinator and a common Poisson point family with the same jump measure, the joint laws of both unkilled coordinates at each fixed time equal the joint laws of the canonical Poisson paths.
-- source:
--   Kyprianou (2006), Chapter 5, bivariate marginal law identification.

import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.canonicalBivariatePoissonMarginalsV1
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (X Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η d e : ℝ) (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (h : IsKilledBivariateSubordinator P X Y death η d e Pi)
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q) :
    let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Λ) =>
      c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ t : NNReal, P.map (fun w => (X t w,Y t w)) =
      Q.map (fun w => (C Prod.fst d t w,C Prod.snd e t w)) := by sorry
