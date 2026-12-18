-- Prove2me | Theorems.hex_99.hex_a9.Thm_InfoPotentialQIC_lemma_6_5
-- name    : InfoPotentialQIC.lemma_6_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:50.954176+00:00
-- url     : https://prove2.me/theorems/99a99788-b65b-50b7-8a90-861c9114eb21
-- title:
--   Lemma 6.5 — explicit lower bound for the terminal change of $F_u$
-- statement:
--   For every $u\in[1,2]$, $z\in[0,1/2]$, $s\in[0,1]$ and $\omega\in\mathbb C$ with $|\omega|\le1$,
--   $$F_u(\hat\rho_{TQ}(s,\omega,z),\sigma_{TQ}(s,\omega,z))-F_u(\hat\rho_{TQ}(1,1,z),\sigma_{TQ}(1,1,z))\ge\tfrac12(1-\operatorname{Re}\omega)z-\tfrac{128}3(1-s)-442z^2 .$$
--
--   Differences from the source: none.
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 6.5, p. 22

import Mathlib
import Definitions.hex_3f.hex_8e.Def_InfoPotentialQIC_Reduced

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 6.5, p. 22. For every `u ∈ [1, 2]`, `z ∈ [0, 1/2]`,
`s ∈ [0, 1]` and `ω ∈ ℂ` with `|ω| ≤ 1`,
`F_u(ρ̂_TQ(s, ω, z), σ_TQ(s, ω, z)) − F_u(ρ̂_TQ(1, 1, z), σ_TQ(1, 1, z))
  ≥ ½(1 − Re ω) z − (128/3)(1 − s) − 442 z²`. -/
theorem lemma_6_5 (u z s : ℝ) (ω : ℂ) (hu : u ∈ Set.Icc (1 : ℝ) 2) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hω : ‖ω‖ ≤ 1) :
    1 / 2 * (1 - ω.re) * z - 128 / 3 * (1 - s) - 442 * z ^ 2 ≤
      Fu u (rhoHat s ω z) (sigmaTQ s ω z) - Fu u (rhoHat 1 1 z) (sigmaTQ 1 1 z) := by sorry

end InfoPotentialQIC
