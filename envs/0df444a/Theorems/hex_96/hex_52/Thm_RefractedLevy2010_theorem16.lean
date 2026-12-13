-- Prove2me | Theorems.hex_96.hex_52.Thm_RefractedLevy2010_theorem16
-- name    : RefractedLevy2010.theorem16
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T12:58:29.993104+00:00
-- url     : https://prove2.me/theorems/96521049-80bc-5513-8b6d-cd664a756dfb
-- title:
--   Theorem 16: bounded-variation scale convolution identity
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $q\ge0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Assume $X$ has bounded variation and $0\le m\le u\le v$. Define $w_m(t)=W(t)+\delta\int_m^t V(t-z)W'(z)\,dz$. With $\nu$ the signed negative-jump Lévy measure,
--
--   $$
--   \int_0^\infty\left(\int_{(-\infty,-s)}W(s+y+m)\nu(dy)\right)\left(\frac{V(v-m-s)V(u-m)}{V(v-m)}-V(u-m-s)\right)ds=-\frac{V(u-m)}{V(v-m)}w_m(v)+w_m(u).
--   $$
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 32–34.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.theorem16
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (m u v : ℝ) (hm : 0 ≤ m) (hmu : m ≤ u) (huv : u ≤ v) :
    (∫ s in Ioi (0 : ℝ),
      (∫ y in Iio (-s), W (s+y+m) ∂X.ν) *
        (V (v-m-s) / V (v-m) * V (u-m) - V (u-m-s))) =
      -V (u-m) / V (v-m) * w W V δ m v 0 + w W V δ m u 0 := by sorry
