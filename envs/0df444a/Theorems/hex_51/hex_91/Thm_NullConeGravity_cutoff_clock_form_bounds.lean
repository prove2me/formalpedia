-- Prove2me | Theorems.hex_51.hex_91.Thm_NullConeGravity_cutoff_clock_form_bounds
-- name    : NullConeGravity.cutoff_clock_form_bounds
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:04:49.345376+00:00
-- url     : https://prove2.me/theorems/519122cc-aacd-40b6-bdf3-9234780e1687
-- title:
--   The two-sided fixed-area gravitational clock bound (Eq. C.11)
-- statement:
--   On a fixed-area sector as in Eqs. (4.25)–(4.27), with finite angular measure, take $0\le\epsilon\le1$ and a focusing cutoff $c\ge0$. The positive square root of the total angular density $a$ is injective and has dense range. On that range, write $\phi=a^{-1/2}\psi$. The cutoff clock form is integrable and satisfies both inequalities of Eq. (C.11):
--   $$(1-\epsilon)A\|\phi\|^2\ \le\ Q_c[\psi]\ \le\ (1-\epsilon)A e^c\|\phi\|^2.$$
--
--   The scalar identity $w_c(e^{-\xi})=e^{\min(\xi,c)}$ identifies the continuous functional calculus weight with the paper’s spectral cutoff. Its positive square root is $e^{\min(\xi,c)/2}$, the half-weight in Eq. (4.27). The hypotheses are positive angular densities with the fixed-area first and second moments, measurable cutoff energies, and positive contraction heat operators for focusing. The Hilbert space can be infinite-dimensional and the inverse density root acts only on its natural domain.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §4.3, Eqs. (4.24)–(4.27), and Appendix C.2, p. 65, Eq. (C.11). https://arxiv.org/html/2611.34924v1#A3.E11

import Definitions.hex_fd.hex_82.Def_NullConeGravity_cutoffClockForm

open MeasureTheory Set NullConeGravity

theorem NullConeGravity.cutoff_clock_form_bounds {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure Y} [IsFiniteMeasure μ] {ε : ℝ} (D : FixedAreaClockSector μ ε H)
    (hε : ε ∈ Icc 0 1) (c : ℝ) (hc : 0 ≤ c) :
    (∀ ξ : ℝ, cutoffClockSymbol c (Real.exp (-ξ)) = Real.exp (min ξ c)) ∧
    (∀ ξ : ℝ, Real.sqrt (cutoffClockSymbol c (Real.exp (-ξ))) = Real.exp (min ξ c / 2)) ∧
    Function.Injective (fun x : H => (CFC.sqrt D.totalDensity) x) ∧
    DenseRange (fun x : H => (CFC.sqrt D.totalDensity) x) ∧
    ∀ ψ : D.formDomain, let φ := D.inverseDensityRoot ψ
      (CFC.sqrt D.totalDensity) φ = (ψ : H) ∧
      Integrable (fun p : Y × ℝ => cutoffFocusingEnergy c (D.heat p.1 p.2) (D.density p.1 φ))
        (μ.prod (volume.restrict (Ioc ε 1))) ∧
      (1 - ε) * D.area * ‖φ‖ ^ 2 ≤ cutoffClockForm D c ψ ∧
      cutoffClockForm D c ψ ≤ (1 - ε) * D.area * Real.exp c * ‖φ‖ ^ 2 := by sorry
