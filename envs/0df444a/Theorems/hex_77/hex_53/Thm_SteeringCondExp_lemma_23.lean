-- Prove2me | Theorems.hex_77.hex_53.Thm_SteeringCondExp_lemma_23
-- name    : SteeringCondExp.lemma_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:32:25.602374+00:00
-- url     : https://prove2.me/theorems/775395a2-68fc-5dcc-8efd-50872312b4f6
-- title:
--   Lemma 23 — positivity in a unital JB-subalgebra is intrinsic
-- statement:
--   Let $N$ be a JB-algebra, $N_0\subset N$ a JB-subalgebra containing $1$ and $x\in N_0$. Then $x\ge0$ in $N_0$ if and only if $x\ge 0$ in $N$.
--
--   Differences from the source:
--   - encoding: x ≥ 0 in a JB-algebra (σ(x) ⊂ [0, ∞) in C(x)) → x = y ∘ y for some y (in N₀ for positivity in N₀); reason: in a JB-algebra the positive cone is exactly the set of squares [58, 3.3]; no instance changes
-- source:
--   arXiv:2608.10783v1, Lemma 23, p. 20 (PDF page 20)

import Mathlib
import Definitions.hex_71.hex_b0.Def_SteeringCondExp_JBAlgebra

open SteeringCondExp.JB SteeringCondExp.JB.JBAlgebra

namespace SteeringCondExp

/-- Lemma 23 (arXiv:2608.10783v1, p. 20): positivity in a JB-subalgebra `N₀ ⊂ N` containing
`1` is intrinsic: for `x ∈ N₀`, `x ≥ 0` in `N₀` iff `x ≥ 0` in `N`. -/
theorem lemma_23 {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [JBAlgebra N] (N₀ : Submodule ℝ N) (hN₀ : IsUnitalJBSubalgebra N₀) (x : N) (hx : x ∈ N₀) :
    IsPosIn N₀ x ↔ IsPos x := by sorry

end SteeringCondExp
