-- Prove2me | Theorems.hex_a4.hex_85.Thm_Kyprianou_Ch10_Levy_prm_extract_pointFamily_corrected
-- name    : Kyprianou.Ch10.Levy.prm_extract_pointFamily_corrected
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T08:32:39.359193+00:00
-- url     : https://prove2.me/theorems/a4850f56-9932-5b11-97a4-2753acf581f8
-- title:
--   PRM to point-family extraction for the Corrected decomposition (C0 re-scoped)
-- statement:
--   Let (B, N, Xgauss, Xlarge, Xsmall, F) be the witnesses of the corrected Levy-Ito decomposition (theorem levyItoDecompositionCorrected, dfab66e8) for a Levy measure nu, with B the Brownian motion and N the Poisson random measure on the same probability space (Omega_0, P). Then there is a Poisson point family (K, X) with intensity volume x nu on the SAME space (Omega_0, P), extracted from N, such that the PRM counts agree with the point-family counts almost everywhere on every non-negative-time rectangle of finite intensity. This is the re-scoped C0: the SCOPE section 3 form for an arbitrary N on an arbitrary space is false (on the counting-measure space sigma(N) is everything, so the junk coordinates X k n, which must be independent of sigma(N) and non-degenerate, cannot exist); the extraction needs the independent randomness carried by the Brownian component B, which is why the full Corrected bundle is in scope.
-- source:
--   Ch10 Build 11 Phase 1 step (b) C0 (SCOPE.md section 3, re-scoped: see RUN_LOG.md obstruction O2 — the arbitrary-N form is false, counting-measure-space counterexample; falsify-first simulations PASS in c0c1/falsify_c0c1.py; conclusion mirrors the count_agree field of the coupling Def 1477ae8b).

import Definitions.hex_14.hex_77.Def_Kyprianou_Ch10_LevyStochCalc_Coupling_SmallJump
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.Kyprianou.Ch10.Levy.prm_extract_pointFamily_corrected
    {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    {a : ℝ} {σ : ℝ≥0}
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {B : LevyStochCalc.Brownian.BrownianMotion P}
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    {Xgauss Xlarge Xsmall : ℝ≥0 → Ω₀ → ℝ}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀)}
    (hgauss : ∀ t ω, Xgauss t ω = (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ))
    (hlarge : ∀ t ω, Xlarge t ω = Kyprianou.largeJumpProcess P ν N t ω)
    (hXgauss : ProbabilityTheory.IsLevyProcess Xgauss P)
    (hXlarge : ProbabilityTheory.IsLevyProcess Xlarge P)
    (hXsmall : ProbabilityTheory.IsLevyProcess Xsmall P)
    (hfil : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ)
    (hmart : MeasureTheory.Martingale Xsmall ℱ P)
    (hmem : ∀ t, MemLp (Xsmall t) 2 P)
    (hcad : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0,
        ContinuousWithinAt (fun s => Xsmall s ω) (Set.Ici t) t) ∧
      Set.Countable
        {t : ℝ≥0 | ¬ ContinuousAt (fun s => Xsmall s ω) t} ∧
      ∀ t : ℝ≥0, 0 < t →
        ∃ l : ℝ,
          Tendsto (fun s => Xsmall s ω) (nhdsWithin t (Set.Iio t)) (nhds l) ∧
          (Xsmall t ω ≠ l → |Xsmall t ω - l| < 1))
    (hchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (Xsmall t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          ∫ x in Set.Ioo (-1 : ℝ) 1,
            ProbabilityTheory.levyCompensatedIntegrand ξ x ∂ν))
    (hindep : Kyprianou.IndependentLevyItoComponents P Xgauss Xlarge Xsmall)
    (hsum : ProbabilityTheory.IsLevyProcess
      (fun t ω => Xgauss t ω + Xlarge t ω + Xsmall t ω) P)
    (hsumchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun
        (P.map (fun ω => Xgauss t ω + Xlarge t ω + Xsmall t ω)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨-a, σ ^ 2, ν, hν⟩ ξ)) :
    ∃ K : ℕ → Ω₀ → ℕ, ∃ X : ℕ → ℕ → Ω₀ → ℝ × ℝ,
      ProbabilityTheory.IsPoissonPointFamily K X ((volume : Measure ℝ).prod ν) P ∧
      ∀ (s t : ℝ) (Bset : Set ℝ), 0 ≤ s → MeasurableSet Bset →
        ((volume : Measure ℝ).prod ν) (Set.Ioc s t ×ˢ Bset) < ⊤ →
        ∀ᵐ ω ∂P, N.N ω (Set.Ioc s t ×ˢ Bset) =
          ProbabilityTheory.poissonRandomMeasure K X ω (Set.Ioc s t ×ˢ Bset) := by sorry
