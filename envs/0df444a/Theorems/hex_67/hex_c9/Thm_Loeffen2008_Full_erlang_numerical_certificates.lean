-- Prove2me | Theorems.hex_67.hex_c9.Thm_Loeffen2008_Full_erlang_numerical_certificates
-- name    : Loeffen2008.Full.erlang_numerical_certificates
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:01:27.928958+00:00
-- url     : https://prove2.me/theorems/67c9955b-e080-591b-a1f0-99d21c5f21be
-- title:
--   Section 6: rigorous certificates for the two illustrated Erlang cases
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Take $q=1/10$, Gaussian coefficient $\sigma\in\{7/5,2\}$ and Laplace exponent
--   $$\psi(u)=\frac{107}{5}u-10+\frac{10}{(1+u)^2}+\frac{\sigma^2u^2}{2},\qquad u\geq0.$$
--    Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$. Set
--   $$S=\{a\geq0:d(a)\leq d(x)\text{ for every }x\geq0\},\qquad a^*=\sup S.$$
--   Then $S$ has greatest element $a^*$, with the following properties.
--
--   1. If $\sigma=7/5$, then $3/10<a^*<1/2$. The function $d$ is not nondecreasing on $[a^*,\infty)$, and there exists $x>a^*$ at which the jump integral of $\Gamma v_{a^*}$ is integrable and
--   $$(\Gamma-q)v_{a^*}(x)>0.$$
--   2. If $\sigma=2$, then $10<a^*<11$ and $d$ is nondecreasing on $[a^*,\infty)$.
-- source:
--   Original derived formal numerical certification targets from Loeffen (2008), Section 6, reprint pp. 9–10, Figures 1–2, https://arxiv.org/pdf/0811.1862.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.erlang_numerical_certificates
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hdiscount : q = 1/10) (s : ℝ) (hs : X.σ = s)
    (hcases : s = 7/5 ∨ s = 2)
    (hψ : ∀ u : ℝ, 0 ≤ u →
      X.ψ u = (107/5)*u-10+10/(1+u)^2+s^2*u^2/2) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧
    (s = 7/5 → a ∈ Ioo (3/10 : ℝ) (1/2) ∧
      ¬ MonotoneOn (scaleDeriv W) (Ici a) ∧
      ∃ x : ℝ, a < x ∧ X.GeneratorIntegrable (barrierValue W a) x ∧
        0 < X.generator (barrierValue W a) x - q * barrierValue W a x) ∧
    (s = 2 → a ∈ Ioo (10 : ℝ) 11 ∧ MonotoneOn (scaleDeriv W) (Ici a)) := by sorry
