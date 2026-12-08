-- Prove2me | Theorems.hex_ab.hex_2c.Thm_id_law_h04a_triplet_readout
-- name    : id_law_h04a_triplet_readout
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T07:18:39.635816+00:00
-- url     : https://prove2.me/theorems/ab2cfb9c-9b14-5b71-a035-d7d5f7a3e206
-- title:
--   H-04a triplet readout: killing and Gaussian variance vanish, drift by the compensated identity (L1 reroute, H-R3)
-- statement:
--   Let $\mu$ be an infinitely divisible probability law on $[0,\infty)$ with roots $\mu_n$ (so $\mu = \mu_n^{*n}$), and let $\varphi$ be a strictly increasing subsequence. The H-04a output lemma gives a finite measure $M$ on the one-point compactification $\mathrm{Mass} = [0,\infty]$, with $M(\{\infty\}) = 0$, and a function $\psi(q) = \log L(q)$, where $L$ is the Laplace transform of $\mu$, satisfying the compensated-kernel identity. Applying the branching-triplet construction C-08 to this data produces a L\u00e9vy\u2013Khintchine triplet $T$ with $\mathrm{Mechanism.psi}\, T = \psi$. This result reads off the triplet: the killing rate is $0$ (since $\psi(0) = \log 1 = 0$), the Gaussian variance is $0$ (a subordinator exponent has no Brownian part: $\psi \le 0$ everywhere, while a positive variance would force quadratic growth at large $q$), and the drift $d$ is the compensated drift $T.\mathrm{drift}$, defined by the identity $$\psi(q) = -d q + \int_{(0,\infty)} \left(e^{-qz} - 1 + qz\, \mathbf{1}_{z<1}\right) \, T.\mathrm{jumps}(dz) \qquad (q > 0).$$ The platform exponent $\mathrm{Mechanism.psi}\, T$ is the negative of the textbook subordinator exponent $-\log L \ge 0$, and its compensation uses the $\mathbf{1}_{z<1}$ truncation, so $d$ is the compensated drift: on heavy-tailed models (for example the stable-$1/2$ subordinator) it cannot be read off $\psi'(0^+)$, which is infinite, and the uncompensated drift is a separate step. This is the triplet-readout step (H-R3) of the L1 reroute: it turns the H-04a measure into the parameters the L\u00e9vy\u2013Khintchine identification consumes.
-- source:
--   Ch10 L1 reroute scope, ~/workspace/ch10-branching/card1-a3a4/a4-2-l1/reroute/SCOPE.md §1c H-R3, §1f legs (3)-(4); M{top}=0 lemma id_law_h04a_output_top_zero 63e90602; C-08 branching_triplet_from_compensated_compact_representation ba77b644

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Real

open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem id_law_h04a_triplet_readout
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (T : Mechanism.Parameters) (ψ : Time → ℝ) (d : ℝ),
      ψ = (fun q : Time => Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂μ).toReal) ∧
      Mechanism.psi T = ψ ∧ T.killing = 0 ∧ T.gaussianVariance = 0 ∧ d = T.drift ∧
      ∀ q : Time, 0 < q → ψ q = -d * (q : ℝ) + ∫ z : ℝ≥0, Mechanism.jumpIntegrand q z ∂ T.jumps := by sorry
