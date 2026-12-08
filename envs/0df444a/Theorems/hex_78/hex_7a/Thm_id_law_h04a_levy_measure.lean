-- Prove2me | Theorems.hex_78.hex_7a.Thm_id_law_h04a_levy_measure
-- name    : id_law_h04a_levy_measure
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T07:08:59.553303+00:00
-- url     : https://prove2.me/theorems/787aa806-8c50-5182-82b9-5d3d94ab004a
-- title:
--   H-04a output reweights to a Levy measure (L1 reroute, H-R2)
-- statement:
--   Let $\\mu$ be an infinitely divisible probability law on $[0,\\infty)$ with roots $\\mu_n$ (so $\\mu = \\mu_n^{*n}$), and let $\\varphi$ be a strictly increasing subsequence. The $M\\{\\top\\}=0$ lemma (63e90602) gives a finite measure $M$ on $\\mathrm{Mass} = [0,\\infty]$ and $\\psi(q) = \\log L(q)$ satisfying the compensated-kernel identity and $M(\\{\\infty\\}) = 0$. Applying C-10 (`reweight_compact_measure_to_levy_measure`, 637bbb6e) to $M$ produces a genuine L\\'evy measure $\\pi$ on $\\mathrm{Time} = [0,\\infty)$: $\\pi(\\{0\\}) = 0$, $\\int \\min(1,z^2)\\,\\pi(dz) < \\infty$, and for every measurable $g$, $$\\int g\\,d\\pi = \\int_{(0,\\infty)} (1-e^{-z})^{-2} g(z)\\,M(dz).$$ This is the C-10 conclusion verbatim. It does NOT by itself give $\\pi$'s Laplace identity $\\int (1-e^{-qz})\\,\\pi(dz) = v(q) - dq$: C-10 supplies only the weak L\\'evy condition, under which that integral can be infinite ($\\nu(dz) = z^{-2}dz$ on $(0,1)$ has $\\int \\min(1,z^2)\\nu = 1$ but $\\int (1-e^{-qz})\\nu = \\infty$). The Laplace identity needs the further near-zero lemmas $\\int (1-e^{-z})^{-1}\\,M(dz) < \\infty$ and $M(\\{0\\}) = 0$, plus the drift $d = v(1) - \\int (1-e^{-z})^{-1}\\,M(dz)$.
-- source:
--   Ch10 L1 reroute scope, ~/workspace/ch10-branching/card1-a3a4/a4-2-l1/reroute/SCOPE.md §1c (H-R2); M{top}=0 lemma 63e90602; C-10 reweight_compact_measure_to_levy_measure 637bbb6e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Real

open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem id_law_h04a_levy_measure
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (M : FiniteMeasure Mass) (ψ : Time → ℝ) (π : Measure Time),
      ψ = (fun q : Time => Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂μ).toReal) ∧
      (∀ q : Time, 0 < q →
        (∫ z, (if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
          (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
            (1-Real.exp (-z.toReal))^2) ∂(M : Measure Mass)) =
          ψ q - ψ 0 + (q:ℝ)*(ψ 0 - ψ 1)) ∧
      (M : Measure Mass) {⊤} = 0 ∧
      π {0} = 0 ∧
      (∫⁻ z : Time, min (1 : Mass) ((z : Mass) ^ 2) ∂π) < ⊤ ∧
      ∀ (g : Time → ℝ), Measurable g →
        (∫ z, g z ∂π) =
        ∫ z in Set.Ioo (0 : Mass) ⊤, ((1 - Real.exp (-z.toReal)) ^ 2)⁻¹ * g z.toNNReal ∂(M : Measure Mass) := by sorry
