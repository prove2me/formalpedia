-- Prove2me | Theorems.hex_58.hex_e1.Thm_FiniteEnergyPlane_phase_contDiffOn_lipschitzOnWith
-- name    : FiniteEnergyPlane.phase_contDiffOn_lipschitzOnWith
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T17:34:52.733398+00:00
-- url     : https://prove2.me/theorems/58e1f5bb-0fa8-4288-98f4-8a328d7d71ba
-- title:
--   The phase of a nonvanishing periodic loop, read through the angle, is C^1 and Lipschitz outside the unit disk
-- statement:
--   Let $\varphi:\mathbb{R}\to\mathbb{C}$ be $C^1$, $1$-periodic and nowhere zero, and put $\Phi(z)=\varphi(\arg z/2\pi)$ and
--   $$a(z)=\frac{\Phi(z)}{\overline{\Phi(z)}}.$$
--   Then:
--   1. $a$ is $C^1$ on $\mathbb{C}\setminus\{0\}$;
--   2. $|a(z)|=1$ for all $z$;
--   3. $a$ is Lipschitz on $\{|z|\ge 1\}$.
--
--   On the unit circle, $a(e^{2\pi i t})=\varphi(t)/\overline{\varphi(t)}$. A point $x$ lies on the real line $\mathbb{R}\varphi(t)$ exactly when $x=a(e^{2\pi it})\,\bar x$. So $a$ encodes the totally real boundary condition $w(e^{2\pi it})\in\mathbb{R}\varphi(t)$ as a unimodular coefficient defined off the origin.
--
--   **Formalization Note** `Complex.arg ∈ (-π, π]`. The map is written out explicitly in the statement, and `starRingEnd ℂ` is complex conjugation.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.EMetricSpace.Lipschitz

namespace FiniteEnergyPlane

open Metric Complex
open scoped Real NNReal ContDiff

/-- Let `φ : ℝ → ℂ` be `C¹`, `1`-periodic and nowhere zero. The map
`a z = φ(arg z / 2π) / conj (φ(arg z / 2π))` is `C¹` on `ℂ \ {0}`, has modulus one everywhere,
and is Lipschitz outside the open unit disk. -/
theorem phase_contDiffOn_lipschitzOnWith (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hper : Function.Periodic φ 1) (h0 : ∀ t, φ t ≠ 0) :
    ContDiffOn ℝ 1 (fun z : ℂ => φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π))))
        {0}ᶜ ∧
      (∀ z : ℂ, ‖φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π)))‖ = 1) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L
        (fun z : ℂ => φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π)))) (ball 0 1)ᶜ := by
  sorry

end FiniteEnergyPlane
