-- Prove2me | Theorems.hex_b8.hex_d8.Thm_CoupledMinMaxHardness_lemma_F_2
-- name    : CoupledMinMaxHardness.lemma_F_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:05.502505+00:00
-- url     : https://prove2.me/theorems/b8d83f17-8df9-53f2-ab69-7230aea892ad
-- title:
--   Lemma F.2 (corrected: ∥Mᵀx∥ ≤ ∥x∥ for x ∈ ℝ^m) — ∥M∥₂ ≤ √(∥M∥₁∥M∥∞), and ∥M∥₁, ∥M∥∞ ≤ 1 make M and Mᵀ nonexpansive
-- statement:
--   For every $M\in\mathbb R^{m\times n}$, $\|M\|_2\le\sqrt{\|M\|_1\|M\|_\infty}$. In particular, if $\|M\|_1\le1$ and $\|M\|_\infty\le1$, then $\|Mx\|\le\|x\|$ for all $x\in\mathbb R^n$ and $\|M^\top x\|\le\|x\|$ for all $x\in\mathbb R^m$. Here $\|M\|_1$, $\|M\|_\infty$ are the maximum absolute column and row sums and $\|M\|_2$ is the Euclidean operator norm (Definition F.1).
--
--   Differences from the source:
--   - correction: ∥Mᵀx∥ ≤ ∥x∥ for all x ∈ ℝⁿ → ∥Mᵀx∥ ≤ ∥x∥ for all x ∈ ℝ^m; reason: typo: Mᵀ acts on ℝ^m; for m ≠ n the printed domain is ill-typed
-- source:
--   arXiv:2411.03248v3, Lemma F.2, p. 51

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_b5.hex_b1.Def_CoupledMinMaxHardness_MatrixNorm

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness

/-- **Lemma F.2** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma F.2,
p. 51). "Given a matrix M ∈ ℝ^{m×n} it holds that ∥M∥₂ ≤ √(∥M∥₁∥M∥∞). In particular if
∥M∥₁, ∥M∥∞ ≤ 1 then ∥Mx∥ ≤ ∥x∥ and ∥Mᵀx∥ ≤ ∥x∥ for all x ∈ ℝⁿ."

**Formalization Note** `∥M∥₂` is the Euclidean operator norm, `∥M∥₁` the maximum absolute column sum
and `∥M∥∞` the maximum absolute row sum (Definition F.1). In `∥Mᵀx∥ ≤ ∥x∥` the vector `x` lies in
`ℝ^m`, the domain of `Mᵀ`. -/
theorem lemma_F_2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    norm2 M ≤ Real.sqrt (norm1 M * normInf M) ∧
    (norm1 M ≤ 1 → normInf M ≤ 1 →
      (∀ x : Fin n → ℝ, nrm (M *ᵥ x) ≤ nrm x) ∧ ∀ x : Fin m → ℝ, nrm (Mᵀ *ᵥ x) ≤ nrm x) := by sorry

end CoupledMinMaxHardness
