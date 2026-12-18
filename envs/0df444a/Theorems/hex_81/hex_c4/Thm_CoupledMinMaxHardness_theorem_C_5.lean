-- Prove2me | Theorems.hex_81.hex_c4.Thm_CoupledMinMaxHardness_theorem_C_5
-- name    : CoupledMinMaxHardness.theorem_C_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:55.235741+00:00
-- url     : https://prove2.me/theorems/81c4ca54-9d41-5e8b-aff6-cb120563f9b6
-- title:
--   Theorem C.5 — α-fixed points of x ↦ Π_K(x − F(x)) solve the VI up to 2α√d, and α-VI solutions are √α-fixed points
-- statement:
--   Let $F$ map $[0,1]^d$ into $[0,1]^d$ and let $K\subseteq[0,1]^d$ be closed and convex. (i) Every $x\in K$ with $\|x-\Pi_K(x-F(x))\|\le\alpha$ satisfies $F(x)^\top(x'-x)\ge-2\alpha\sqrt d$ for all $x'\in K$. (ii) Every $x\in K$ with $F(x)^\top(x'-x)\ge-\alpha$ for all $x'\in K$ satisfies $\|x-\Pi_K(x-F(x))\|\le\sqrt\alpha$.
--
--   Differences from the source:
--   - reading: a convex set K ⊆ [0,1]^d → a closed convex set K ⊆ [0,1]^d; reason: the Euclidean projection Π_K, used in both parts and in Lemma C.1, exists for closed convex sets
--   - encoding: F : [0,1]^d → [0,1]^d → F : ℝ^d → ℝ^d mapping [0,1]^d into [0,1]^d; reason: only the values on the cube enter the statement
-- source:
--   arXiv:2411.03248v3, Theorem C.5, p. 33

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Theorem C.5** (Equivalence between VIs and Fixed Points; Bernasconi, Castiglioni, Celli and
Farina, arXiv:2411.03248v3, Theorem C.5, p. 33). "Given a function F : [0, 1]^d → [0, 1]^d and a
convex set K ⊆ [0, 1]^d the following holds i) Any point x ∈ K which is α-approximate fixed point of
x ↦ Π_K(x − F(x)) satisfy the following VI: F(x)ᵀ(x′ − x) ≥ −2α√d for all x′ ∈ K. ii) Any point
x ∈ K which satisfies the following VI: F(x)ᵀ(x′ − x) ≥ −α for all x′ ∈ K, is a √α-approximate
fixed point of x ↦ Π_K(x − F(x))."

**Formalization Note** `F` is a map of `ℝ^d` sending `[0,1]^d` into `[0,1]^d` (only its values on
the cube matter). `K` is closed, so that the Euclidean projection `Π_K` exists. -/
theorem theorem_C_5 {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ) (hF : ∀ x ∈ cube d, F x ∈ cube d)
    (K : Set (Fin d → ℝ)) (hKconv : Convex ℝ K) (hKclosed : IsClosed K) (hK : K ⊆ cube d)
    (α : ℝ) :
    (∀ x ∈ K, nrm (x - proj K (x - F x)) ≤ α →
      ∀ x' ∈ K, dot (F x) (x' - x) ≥ -(2 * α * Real.sqrt d)) ∧
    (∀ x ∈ K, (∀ x' ∈ K, dot (F x) (x' - x) ≥ -α) →
      nrm (x - proj K (x - F x)) ≤ Real.sqrt α) := by sorry

end CoupledMinMaxHardness
