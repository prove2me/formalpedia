-- Prove2me | Theorems.hex_ae.hex_29.Thm_KLP2012_lemma1
-- name    : KLP2012.lemma1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T18:36:23.065151+00:00
-- url     : https://prove2.me/theorems/ae29c0d8-4767-58b4-8c60-9109dab070b5
-- title:
--   Lemma 1: scale-function values and right derivatives at the origin
-- statement:
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$. For every $q\ge0$, as $x\downarrow0$, $$W^{(q)}(0+)=\begin{cases}1/c,&\sigma=0\text{ and }\int_0^1z\nu(dz)<\infty,\\0,&\text{otherwise,}\end{cases}$$ and $$W^{(q)\prime}(0+)=\begin{cases}2/\sigma^2,&\sigma>0,\\(\nu(0,\infty)+q)/c^2,&\sigma=0,\ \nu(0,\infty)<\infty,\\+\infty,&\text{otherwise.}\end{cases}$$
-- source:
--   A. E. Kyprianou, R. Loeffen and J.-L. Pérez (2012), Optimal control with absolutely continuous strategies for spectrally negative Lévy processes, Journal of Applied Probability 49(1), 150–166, DOI:10.1239/jap/1331216839. Published paper: https://people.bath.ac.uk/ak257/KLP12.pdf. TeX preprint v1 (13 August 2010): https://arxiv.org/abs/1008.2363. pp. 154.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.lemma1
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    Tendsto W (𝓝[>] (0 : ℝ))
        (𝓝 (if X.BoundedVariation then X.drift⁻¹ else 0)) ∧
      ((0 < X.σ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0)
          (𝓝 (2 / X.σ ^ 2))) ∧
       (X.σ = 0 → X.ν (Iio (0 : ℝ)) < ⊤ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0)
          (𝓝 (((X.ν (Iio (0 : ℝ))).toReal + q) / (X.drift ^ 2)))) ∧
       (X.σ = 0 → X.ν (Iio (0 : ℝ)) = ⊤ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0) atTop)) := by sorry
