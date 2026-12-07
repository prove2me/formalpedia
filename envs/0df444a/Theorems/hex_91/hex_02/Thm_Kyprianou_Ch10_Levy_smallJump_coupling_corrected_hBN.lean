-- Prove2me | Theorems.hex_91.hex_02.Thm_Kyprianou_Ch10_Levy_smallJump_coupling_corrected_hBN
-- name    : Kyprianou.Ch10.Levy.smallJump_coupling_corrected_hBN
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T15:41:57.178518+00:00
-- url     : https://prove2.me/theorems/91026cf6-9d6d-5c2c-bd31-042983af1514
-- title:
--   Small-jump coupling for the Corrected decomposition, with B independent of N (C1 + hBN)
-- statement:
--   Let (B, N, Xgauss, Xlarge, Xsmall, F) be the witnesses of the corrected Levy-Ito decomposition (theorem levyItoDecompositionCorrected, dfab66e8) for a Levy measure nu. Assume in addition that the Brownian path sigma-algebra is independent of the PRM evaluation sigma-algebra (hypothesis hBN). Then there is a Poisson point family (K, X) with intensity volume x nu on the SAME space (Omega_0, P) such that IsSmallJumpCoupling N Xsmall K X holds (coupling Def 1477ae8b): the extracted family, count agreement on non-negative-time rectangles, agreement of the compensated band integrals as L^2 elements, and the L^2-limit identification of Xsmall with levyCompensatedSmallJump. This is the twin of C1 (3b96c231) carrying the missing independence hypothesis; without hBN the junk coordinates of the point family cannot be built, because at sigma = 0 the Corrected bundle leaves B possibly built from N's atoms.
-- source:
--   Ch10 Build 11 Phase 2 step 1 (Paul's word 2026-12-07 23:34 PST: add hBN to C0'/C1); twin of C1 3b96c231-8804-51bd-9e05-aa8578ca5267, which is superseded for this route and never proved; hBN in platform form from the PRM Def's joint_past_future_independent and the Brownian Def's joint_increment_independent fields; falsify-first PASS in phase2/twins/falsify_twins.py (sigma=0 countermodel fails hBN: E = F exactly, Indep gap +0.2497; falsify_c0c1.py re-run ALL PASS).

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

theorem _root_.Kyprianou.Ch10.Levy.smallJump_coupling_corrected_hBN
    {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    {a : ℝ} {σ : ℝ≥0}
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {B : LevyStochCalc.Brownian.BrownianMotion P}
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    {Xgauss Xlarge Xsmall : ℝ≥0 → Ω₀ → ℝ}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀)}
    (hgauss : ∀ t ω, Xgauss t ω = (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ))
    (hBN : ProbabilityTheory.Indep
      (⨆ t : ℝ, MeasurableSpace.comap (B.W t) inferInstance)
      (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
        MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P)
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
      Kyprianou.Ch10.Levy.IsSmallJumpCoupling N Xsmall K X := by sorry
