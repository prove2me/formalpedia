-- Prove2me | Theorems.hex_65.hex_d2.Thm_RefractedLevy2010_appendix23
-- name    : RefractedLevy2010.appendix23
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T13:03:11.154552+00:00
-- url     : https://prove2.me/theorems/65d29846-974a-5ade-a4ad-fe45cf61b6dc
-- title:
--   Theorem 23: classical two-sided exit, killed resolvent and overshoot identity
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Assume $X$ is not the negative of a subordinator. Fix $q\ge0$, its scale function $W$, and $a>0$. Write $U_t=x+X_t$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. For a killing time $T$ and a Borel set $B$, let $R_T(B)=\mathbb E[\int_0^\infty e^{-qt}{\bf1}_{\{U_t\in B,\ t<T\}}dt]$. A density assertion means the indicated real function is measurable, nonnegative almost everywhere and $R_T(B)=\int_B f(y)\,dy$ for every Borel $B$, interpreted as a nonnegative extended integral. For every $x\le a$, $\mathbb E[e^{-qT_a^+};T_a^+<T_0^-]=W(x)/W(a)$. For every $x\in[0,a]$, the resolvent killed at $T_0^-\wedge T_a^+$ has density $d_x(y)=W(x)W(a-y)/W(a)-W(x-y)$ on $[0,a]$ and zero elsewhere. For every such $x$ and all nonnegative bounded measurable $f,g$ with $X$ of bounded variation or $f(0)g(0)=0$,
--
--   $$
--   \mathbb E[e^{-qT_0^-}f(U_{T_0^-})g(U_{T_0^--});T_0^-<T_a^+]=\int_0^a\int_{(-\infty,-y)} f(y+s)g(y)d_x(y)\nu(ds)\,dy.
--   $$
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 43. The upper level is strictly positive as in the standing exit setting. Signed jump coordinates are used.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.appendix23
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) :
    (∀ x ≤ a, let U := baseProcess X x
      exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} = W x / W a) ∧
    (∀ x ∈ Icc 0 a, let U := baseProcess X x
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
        (baseDensity W a x)) ∧
    (∀ x ∈ Icc 0 a, ∀ f g : ℝ → ℝ,
      Measurable f → Measurable g →
      (∀ y, 0 ≤ f y ∧ 0 ≤ g y) →
      (∃ M : ℝ, ∀ y, f y ≤ M ∧ g y ≤ M) →
      (X.BoundedVariation ∨ f 0 * g 0 = 0) →
      let U := baseProcess X x
      (∫ ω, if lower U 0 ω < upper U a ω then
        Real.exp (-q*(lower U 0 ω).toReal) *
          f (U (lower U 0 ω).toNNReal ω) *
          g (leftValue U (lower U 0 ω).toNNReal ω) else 0 ∂P) =
        ∫ y in Icc 0 a, (∫ s in Iio (-y), f (y+s) * g y ∂X.ν) *
          baseDensity W a x y) := by sorry
