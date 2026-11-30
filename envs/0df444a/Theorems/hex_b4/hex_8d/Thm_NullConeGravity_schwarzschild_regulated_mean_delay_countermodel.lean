-- Prove2me | Theorems.hex_b4.hex_8d.Thm_NullConeGravity_schwarzschild_regulated_mean_delay_countermodel
-- name    : NullConeGravity.schwarzschild_regulated_mean_delay_countermodel
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T07:50:44.751495+00:00
-- url     : https://prove2.me/theorems/b48d7a7f-72b9-5109-929a-ad8988e4cc86
-- title:
--   A finite ordered-clock model with persistent relative mean delay
-- statement:
--   Fix $0<\epsilon<1$ and a clock-cutoff ratio $b>1-\epsilon$. For every positive $R$, construct two normalized columns of one fixed-area model of the ordered clock, with angular density $R I$ and the same area $4\pi R^2$. The first column has zero focusing. The second has a nonnegative integrated focusing profile that is zero at the cap and bounded independently of $R$. For all focusing cutoffs above this bound both readings lie in $[0,bR]$. With the original Boltzmann weight of the area, their mean area is $4\pi R^2$ and the mean excess over the shear-free reading is $R[b-(1-\epsilon)]/4$. This is a model of the ordered clock assumptions used in the mean-delay argument.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E53 Venkatesa Chandrasekaran, arXiv:2611.34924v1, Eqs. (4.25)–(4.27), (5.39a) and (5.53). The finite model uses the published fixed-area cutoff clock definition and its accepted form bound.

import Definitions.hex_fd.hex_82.Def_NullConeGravity_cutoffClockForm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Set Filter NullConeGravity
open scoped BigOperators Interval InnerProductSpace Topology

theorem NullConeGravity.schwarzschild_regulated_mean_delay_countermodel {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (hμ : μ.real univ = 4 * Real.pi)
    (ε ratio gamma : ℝ) (hε : ε ∈ Ioo 0 1) (hratio : 1 - ε < ratio) :
    ∃ delay > 0, delay = (ratio - (1 - ε)) / 4 ∧ ∃ K ≥ 0, ∀ R > 0,
      ∃ (D : Fin 2 → FixedAreaClockSector μ ε ℂ)
        (ψ : (i : Fin 2) → (D i).formDomain)
        (Xi Q : Fin 2 → ℝ → ℝ),
        (∀ i, (D i).area = (4 * Real.pi) * R^2 ∧
          (D i).totalDensity = algebraMap ℝ (ℂ →L[ℂ] ℂ) ((4 * Real.pi) * R) ∧
          (∀ y z, (D i).density y z = (algebraMap ℝ (ℂ →L[ℂ] ℂ) R) z) ∧
          ‖(ψ i : ℂ)‖ = 1 ∧ Xi i ε = 0) ∧
        (∀ i y v, v ∈ Icc ε 1 →
          Xi i v ∈ Icc 0 K ∧
          0 ≤ Q i v ∧ HasDerivAt (Xi i) (Q i v) v ∧
          Xi i v = (∫ w in ε..v, Q i w) ∧
          (D i).heat y v = algebraMap ℝ (ℂ →L[ℂ] ℂ) (Real.exp (-Xi i v))) ∧
        (∀ v, Xi 0 v = 0) ∧
        ∀ c ≥ K,
          let reading := fun i => cutoffClockForm (D i) c (ψ i)
          let baseline := fun i => (1 - ε) * Real.sqrt ((D i).area / (4 * Real.pi))
          let weight := fun i => Real.exp (-(D i).area / (4 * gamma))
          let Z := ∑ i, weight i
          (∀ i, baseline i ≤ reading i ∧ reading i ∈ Icc 0 (ratio * R)) ∧
          reading 0 = baseline 0 ∧
          reading 1 = baseline 1 + 2 * delay * R ∧ 0 < Z ∧
          (∑ i, weight i * (D i).area) / Z = (4 * Real.pi) * R^2 ∧
          (∑ i, weight i * (reading i - baseline i)) / Z = delay * R := by sorry
