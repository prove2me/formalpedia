-- Prove2me | Theorems.hex_bf.hex_9a.Thm_SteeringCondExp_lemma_24
-- name    : SteeringCondExp.lemma_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:32:42.403489+00:00
-- url     : https://prove2.me/theorems/bf9a2788-8f2a-5bac-8a8e-a8eabf4078fa
-- title:
--   Lemma 24 — $U_x$ preserves positivity in JB-algebras
-- statement:
--   In a JB-algebra $N$, if $b\ge0$ then $U_x(b)=2x\circ(x\circ b)-x^2\circ b\ge0$ for every $x\in N$.
--
--   Differences from the source:
--   - encoding: x ≥ 0 in a JB-algebra (σ(x) ⊂ [0, ∞) in C(x)) → x = y ∘ y for some y (in N₀ for positivity in N₀); reason: in a JB-algebra the positive cone is exactly the set of squares [58, 3.3]; no instance changes
-- source:
--   arXiv:2608.10783v1, Lemma 24, p. 20 (PDF page 20)

import Mathlib
import Definitions.hex_71.hex_b0.Def_SteeringCondExp_JBAlgebra

open SteeringCondExp.JB SteeringCondExp.JB.JBAlgebra

namespace SteeringCondExp

/-- Lemma 24 (arXiv:2608.10783v1, p. 20): in a JB-algebra `N`, if `b ≥ 0` then
`U_x(b) = 2 x ∘ (x ∘ b) − x² ∘ b ≥ 0` for every `x ∈ N`. -/
theorem lemma_24 {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [JBAlgebra N] (b : N) (hb : IsPos b) (x : N) : IsPos (U x b) := by sorry

end SteeringCondExp
