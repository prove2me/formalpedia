-- Prove2me | Theorems.hex_5e.hex_04.Thm_DiazModulus_exists_pencil_member_finrank_ker_ge
-- name    : DiazModulus.exists_pencil_member_finrank_ker_ge
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:23:59.653514+00:00
-- url     : https://prove2.me/theorems/5e045452-924b-5b2e-b73c-166af2cde3cf
-- title:
--   Over an algebraically closed field, a pencil uφ₁ + vφ₂ : V → W mapping V₀ (codimension 2) into W₀ (dimension ≤ 1) has a member with kernel of dimension ≥ dim V₀
-- statement:
--   Let $k$ be an algebraically closed field, $V, W$ finite-dimensional $k$-vector spaces, $V_0 \subseteq V$ with $\dim V = \dim V_0 + 2$, $W_0 \subseteq W$ with $\dim W_0 \le 1$ and either $W_0 = 0$ or $\dim W \le \dim W_0 + 2$, and $\varphi_1, \varphi_2 : V \to W$ linear maps with $\varphi_i(V_0) \subseteq W_0$. Then there is $(u, v) \ne (0, 0)$ in $k^2$ with $\dim \ker(u\varphi_1 + v\varphi_2) \ge \dim V_0$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 7 (the determinant of the induced 2 × 2 maps is a binary quadratic form, which has a nontrivial zero). The alternative hypothesis on W₀ is needed for the statement to hold. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 7, determinant argument: a pencil `uφ₁ + vφ₂ : V → W` mapping `V₀` (codim 2) into `W₀`
(dim ≤ 1, codim ≤ 2 or zero) has a member with kernel of dimension `≥ dim V₀` (k alg. closed). -/
theorem exists_pencil_member_finrank_ker_ge {k : Type*} [Field k] [IsAlgClosed k] {V W : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (V₀ : Submodule k V) (W₀ : Submodule k W) (φ₁ φ₂ : V →ₗ[k] W)
    (hV : Module.finrank k V = Module.finrank k V₀ + 2) (hW₀ : Module.finrank k W₀ ≤ 1)
    (hW : W₀ = ⊥ ∨ Module.finrank k W ≤ Module.finrank k W₀ + 2)
    (h₁ : ∀ x ∈ V₀, φ₁ x ∈ W₀) (h₂ : ∀ x ∈ V₀, φ₂ x ∈ W₀) :
    ∃ u v : k, ¬ (u = 0 ∧ v = 0) ∧
      Module.finrank k V₀ ≤ Module.finrank k (LinearMap.ker (u • φ₁ + v • φ₂)) := by
  sorry

end DiazModulus
