-- Prove2me | Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
-- name    : RefractedLevy2010.scalePair
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T12:51:21.967259+00:00
-- url     : https://prove2.me/theorems/bc1c15a7-b260-5ac1-b4ef-488da43fce72
-- title:
--   Scale-function existence for the original and perturbed exponents
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $q\ge0$. There exist scale functions $W,V$ and greatest nonnegative roots $p,r$ for the respective exponents $\psi(\theta)$ and $\psi(\theta)-\delta\theta$ at discount $q$. Both scale functions vanish below zero, are nonnegative, continuous and nondecreasing on $[0,\infty)$ and have Laplace transforms $(\psi(\theta)-q)^{-1}$ and $(\psi(\theta)-\delta\theta-q)^{-1}$ above their respective roots. When $q>0$, $0<p<r$.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 27. The existence clause ensures nonvacuity of the fluctuation identities.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.scalePair
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 ≤ q) :
    ∃ (W V : ℝ → ℝ) (p r : ℝ), IsScaleFunction X q W ∧
      IsScale (fun θ => X.ψ θ - δ*θ) q V ∧
      IsRoot X.ψ q p ∧ IsRoot (fun θ => X.ψ θ - δ*θ) q r ∧
      (0 < q → 0 < p ∧ p < r) := by sorry
