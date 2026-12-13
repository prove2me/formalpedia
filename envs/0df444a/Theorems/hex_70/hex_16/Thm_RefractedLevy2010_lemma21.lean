-- Prove2me | Theorems.hex_70.hex_16.Thm_RefractedLevy2010_lemma21
-- name    : RefractedLevy2010.lemma21
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T12:59:24.923081+00:00
-- url     : https://prove2.me/theorems/7016e839-0287-50b3-b1d9-df9954c442ef
-- title:
--   Lemma 21: atom-free approximation limits in unbounded variation
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $X_n$ be a sequence of bounded-variation spectrally negative Lévy processes on the same probability space (with their own filtrations), each satisfying the drift constraint for $\delta$, converging almost surely uniformly on each compact time interval to $X$; if $X$ has unbounded variation their bounded-variation drifts tend to infinity. For the same initial reserve $x$ and threshold $b$, let $U_n$ be their strong solutions. Let $U$ be a jointly measurable càdlàg process to which $U_n$ converges almost surely uniformly on each compact time interval. Assume $X$ has unbounded variation. For every real $a$, $P(U_t=a)=0$ for Lebesgue-almost every $t>0$.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 37.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.lemma21
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (U : ℝ≥0 → Ω → ℝ) (hregular : Regular U)
    (hlimit : UniformOnCompacts P Un U) :
    ∀ a : ℝ, NoOccupationAtom P U a := by sorry
