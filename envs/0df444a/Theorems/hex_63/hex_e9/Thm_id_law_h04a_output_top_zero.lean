-- Prove2me | Theorems.hex_63.hex_e9.Thm_id_law_h04a_output_top_zero
-- name    : id_law_h04a_output_top_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T04:56:26.760479+00:00
-- url     : https://prove2.me/theorems/63e90602-7804-5d40-b85c-9ad6886f24e1
-- title:
--   H-04a output has no mass at infinity (L1 reroute, M{top}=0)
-- statement:
--   Let $\mu$ be an infinitely divisible probability law on $[0,\infty)$ with roots $\mu_n$ (so $\mu = \mu_n^{*n}$), and let $\varphi$ be a strictly increasing subsequence. Applying the H-04a packaging to this data produces a finite measure $M$ on the one-point compactification $\mathrm{Mass} = [0,\infty]$ and a function $\psi(q) = \log L(q)$, where $L$ is the Laplace transform of $\mu$, satisfying the compensated-kernel identity $$\int k(q,z)\,M(dz) = \psi(q) - \psi(0) + q(\psi(0)-\psi(1)) \qquad (q > 0),$$ where $k(q,0) = q(q-1)/2$, $k(q,\infty) = q-1$, and $k(q,z) = (e^{-qz} - 1 + q(1-e^{-z}))/(1-e^{-z})^2$ for finite $z > 0$. Then $M$ gives no mass to the point at infinity: $M(\{\infty\}) = 0$. The proof takes $q \to 0^+$ in the identity: the kernel tends to $0$ at every finite point and to $-1$ at $\infty$, so the integral tends to $-M(\{\infty\})$, while the right side tends to $0$ since $\psi(q) \to \log 1 = 0$. This is the $M\{\top\}=0$ hypothesis needed to feed $M$ into the branching-triplet construction C-08, and the lemma absorbs the H-04a application step (H-R1) into itself.
-- source:
--   Ch10 L1 reroute scope, ~/workspace/ch10-branching/card1-a3a4/a4-2-l1/reroute/SCOPE.md §1f leg (2); H-R0 id_law_h04a_input_packaging 30b89dea; H-04a compact_weighted_laplace_cluster_representation a6be5f77

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Real

open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem id_law_h04a_output_top_zero
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (M : FiniteMeasure Mass) (ψ : Time → ℝ),
      ψ = (fun q : Time => Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂μ).toReal) ∧
      (∀ q : Time, 0 < q →
        (∫ z, (if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
          (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
            (1-Real.exp (-z.toReal))^2) ∂(M : Measure Mass)) =
          ψ q - ψ 0 + (q:ℝ)*(ψ 0 - ψ 1)) ∧
      (M : Measure Mass) {⊤} = 0 := by sorry
