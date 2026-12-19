-- Prove2me | Theorems.hex_5e.hex_a5.Thm_BoundedPrimeGap_bombieri_vinogradov
-- name    : BoundedPrimeGap.bombieri_vinogradov
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-19T09:54:38.467484+00:00
-- url     : https://prove2.me/theorems/5ea575d3-f5d2-5798-b838-141cad83bb32
-- title:
--   Bombieri–Vinogradov theorem
-- statement:
--   For every $0<\theta<1/2$ and every $A\ge1$ there is a constant $C$ such that for all $x\ge2$, $\sum_{q\le x^{\theta}} \Delta_{\max}(x,q)\le C\,x/(\log x)^{A}$, where $\Delta_{\max}(x,q)$ is the maximum, over reduced residues $b\bmod q$, of the discrepancy of the von Mangoldt function on $[x,2x)$ in the class $b$ against its mean over reduced classes. This is the classical unconditional equidistribution input, Lemma 2.28 (`lem:bombieri_vinogradov_theorem`) of the paper.
-- source:
--   Song and Yue, hexagon:2612.02650v1 — Lemma 2.28, citing Polymath8b [Theorem 2.3]. https://hexagonmath.org/2612.02650v1

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2

namespace BoundedPrimeGap

theorem bombieri_vinogradov :
  ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
    (∑ q ∈ (Finset.range (Nat.floor ((x : ℝ) ^ θ) + 1)).filter (fun q => 1 ≤ q), maxDisc x q)
      ≤ C * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
  sorry

end BoundedPrimeGap
