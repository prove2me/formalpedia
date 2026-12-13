-- Prove2me | Theorems.hex_50.hex_08.Thm_RefractedLevy2010_convolution
-- name    : RefractedLevy2010.convolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T13:05:00.189439+00:00
-- url     : https://prove2.me/theorems/50089f08-878a-54f7-89d5-e1e75562cd4f
-- title:
--   Section 8: convolution identity for the drift shift
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $q\ge0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. For each $a\ge0$,
--
--   $$
--   \delta\int_0^aV(a-y)W(y)\,dy=\int_0^aV(y)\,dy-\int_0^aW(y)\,dy.
--   $$
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 39.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.convolution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 ≤ a) :
    δ * (∫ y in (0 : ℝ)..a, V (a-y)*W y) =
      (∫ y in (0 : ℝ)..a, V y) - (∫ y in (0 : ℝ)..a, W y) := by sorry
