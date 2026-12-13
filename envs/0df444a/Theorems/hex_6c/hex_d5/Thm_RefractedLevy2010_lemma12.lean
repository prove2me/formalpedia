-- Prove2me | Theorems.hex_6c.hex_d5.Thm_RefractedLevy2010_lemma12
-- name    : RefractedLevy2010.lemma12
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T12:56:51.418713+00:00
-- url     : https://prove2.me/theorems/6cd5b9fc-625a-549b-ac39-f99c31085874
-- title:
--   Lemma 12: uniform strong approximation of refracted paths
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $X_n$ be a sequence of bounded-variation spectrally negative Lévy processes on the same probability space (with their own filtrations), each satisfying the drift constraint for $\delta$, converging almost surely uniformly on each compact time interval to $X$; if $X$ has unbounded variation their bounded-variation drifts tend to infinity. For the same initial reserve $x$ and threshold $b$, let $U_n$ be their strong solutions. There exists a jointly measurable càdlàg process $U$ such that for every finite $T\ge0$, $\sup_{0\le t\le T}|U_n(t)-U(t)|\to0$ almost surely.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 31–32.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.lemma12
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n)) :
    ∃ U : ℝ≥0 → Ω → ℝ, Regular U ∧ UniformOnCompacts P Un U := by sorry
