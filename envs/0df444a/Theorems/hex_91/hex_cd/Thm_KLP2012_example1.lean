-- Prove2me | Theorems.hex_91.hex_cd.Thm_KLP2012_example1
-- name    : KLP2012.example1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T18:44:56.631055+00:00
-- url     : https://prove2.me/theorems/91cd6c26-93aa-5c15-a007-c02c70f6dd20
-- title:
--   Example 1: a Gamma(2,1) risk process for which no refraction strategy is optimal
-- statement:
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$. Let the claim-size density be $z e^{-z}$ with arrival rate $10$, so the Lévy density is $10ze^{-z}$, and let the premium rate be $c=20.67$. Take $q=0.1$ and $\delta=20.59$. Then $X$ is a Cramér–Lundberg risk process with Gamma$(2,1)$ claims. Its scale function has a three-term exponential representation from the three distinct roots of $\psi(\theta)-q$. In this example $W^{(q)\prime\prime}(x)>0$ for all $x>0$, so the singular reflection problem has optimal barrier zero. For the rate-capped problem, $h$ is strictly increasing and $b^*=0$. Nevertheless $v_0'(3.15)=1.0005>1$, so the HJB condition fails and the refraction strategy at zero is not optimal. Since no positive refraction threshold maximises the candidate value at zero, no refraction strategy is optimal for this restricted problem.
-- source:
--   A. E. Kyprianou, R. Loeffen and J.-L. Pérez (2012), Optimal control with absolutely continuous strategies for spectrally negative Lévy processes, Journal of Applied Probability 49(1), 150–166, DOI:10.1239/jap/1331216839. Published paper: https://people.bath.ac.uk/ak257/KLP12.pdf. TeX preprint v1 (13 August 2010): https://arxiv.org/abs/1008.2363. pp. 162–163. The source reports v'_0(3.15)=1.0005 numerically. The formal statement records only the strict inequality >1; exact numerical certification is a proof obligation.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.example1
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (W Wtilde : ℝ → ℝ)
    (hW : IsScaleFunction X (1/10) W)
    (hWt : IsScale (fun θ => X.ψ θ - (2059/100)*θ) (1/10) Wtilde)
    (hBV : X.BoundedVariation) (hc : X.drift = 2067/100)
    (hdensity : LevyDensity X (fun z => 10*z*Real.exp (-z)))
    (hψ : ∀ θ ≥ (0 : ℝ),
      X.ψ θ = (2067/100)*θ - 10*(1-((1+θ)⁻¹)^2))
    (p φ : ℝ)
    (hp : IsRoot X.ψ (1/10) p)
    (hφ : IsRoot (fun θ => X.ψ θ - (2059/100)*θ) (1/10) φ) :
    (∀ x > (0 : ℝ), 0 < iteratedDeriv 2 W x) ∧
      (∀ b ≥ (0 : ℝ), ∀ y > b,
        hFunction Wtilde W (1/10) (2059/100) φ b <
          hFunction Wtilde W (1/10) (2059/100) φ y) ∧
      bStar Wtilde W (1/10) (2059/100) φ = 0 ∧
      1 < deriv (refractionValue Wtilde W (1/10) (2059/100) φ 0) (315/100) ∧
      (∀ b ≥ (0 : ℝ), ∀ U : ℝ → ℝ≥0 → Ω → ℝ,
        RefractionFamily X (2059/100) b U →
          ¬ (∀ x ≥ (0 : ℝ),
            strategyValue X (1/10) x (2059/100)
              (refractionRate b (2059/100) (U x)) =
              optimalValue X (1/10) (2059/100) x)) := by sorry
