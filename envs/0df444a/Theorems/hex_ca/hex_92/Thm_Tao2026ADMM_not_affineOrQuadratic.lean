-- Prove2me | Theorems.hex_ca.hex_92.Thm_Tao2026ADMM_not_affineOrQuadratic
-- name    : Tao2026ADMM.not_affineOrQuadratic
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:27:10.188275+00:00
-- url     : https://prove2.me/theorems/ca92f29a-b32b-5628-bdb3-fdad4f485edf
-- title:
--   A function vanishing near 0 but not everywhere is neither affine nor quadratic
-- statement:
--   If theta = 0 near the origin and theta(w) is nonzero for some w, theta is not of the form <Qu, u> + <a, u> + c.
-- source:
--   Min Tao, Short periodic counterexamples for multiplier-relaxed ADMM, arXiv:2612.20876 (2026), Proof of Theorem 2.1

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib

namespace Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem not_affineOrQuadratic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : E → ℝ) (h0 : ∀ᶠ w in 𝓝 0, θ w = 0) (h1 : ∃ w, θ w ≠ 0) :
    ¬ IsAffineOrQuadratic θ := by
  sorry

end Tao2026ADMM
