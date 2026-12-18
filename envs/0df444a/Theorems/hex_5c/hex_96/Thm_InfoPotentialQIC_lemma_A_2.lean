-- Prove2me | Theorems.hex_5c.hex_96.Thm_InfoPotentialQIC_lemma_A_2
-- name    : InfoPotentialQIC.lemma_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:49.809181+00:00
-- url     : https://prove2.me/theorems/5c9600b0-09ac-5e22-8f77-ea41053541ac
-- title:
--   Lemma A.2 — replacing the first overlap $s$ by $1$
-- statement:
--   For $u\in[1,2]$, $z\in[0,1/2]$, $s\in[0,1]$ and $|\omega|\le1$,
--   $$\big|F_u(\hat\rho_{TQ}(s,\omega,z),\sigma_{TQ}(s,\omega,z))-F_u(\hat\rho_{TQ}(1,\omega,z),\sigma_{TQ}(1,\omega,z))\big|\le\tfrac{128}3(1-s).$$
--
--   Differences from the source: none.
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma A.2, p. 28

import Mathlib
import Definitions.hex_3f.hex_8e.Def_InfoPotentialQIC_Reduced

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma A.2, p. 28. For `u ∈ [1, 2]`, `z ∈ [0, 1/2]`,
`s ∈ [0, 1]` and `|ω| ≤ 1`,
`|F_u(ρ̂_TQ(s, ω, z), σ_TQ(s, ω, z)) − F_u(ρ̂_TQ(1, ω, z), σ_TQ(1, ω, z))| ≤ (128/3)(1 − s)`. -/
theorem lemma_A_2 (u z s : ℝ) (ω : ℂ) (hu : u ∈ Set.Icc (1 : ℝ) 2) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hω : ‖ω‖ ≤ 1) :
    |Fu u (rhoHat s ω z) (sigmaTQ s ω z) - Fu u (rhoHat 1 ω z) (sigmaTQ 1 ω z)| ≤
      128 / 3 * (1 - s) := by sorry

end InfoPotentialQIC
