-- Prove2me | Theorems.hex_ae.hex_26.Thm_DiazModulus_finrank_add_finrank_le_of_trace_form_orthogonal
-- name    : DiazModulus.finrank_add_finrank_le_of_trace_form_orthogonal
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:12.965538+00:00
-- url     : https://prove2.me/theorems/ae265daa-dc47-5e0b-87a0-7ccb86c8b5e0
-- title:
--   If (x, y) ↦ ψ₀(xy) is nondegenerate on a finite-dimensional algebra A and ψ₀(IJ) = 0, then dim I + dim J ≤ dim A
-- statement:
--   Let $k$ be a field, $A$ a finite-dimensional commutative $k$-algebra and $\psi_0 : A \to k$ a linear form such that $\psi_0(xy) = 0$ for all $y \in A$ implies $x = 0$. If $I, J \subseteq A$ are subspaces with $\psi_0(xy) = 0$ for all $x \in I$ and $y \in J$, then $\dim I + \dim J \le \dim A$.
-- source:
--   Standard linear algebra; used in Step 6 of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026). Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- If `ψ₀(IJ) = 0` for a nondegenerate `ψ₀`, then `dim I + dim J ≤ dim A` (Step 6). -/
theorem finrank_add_finrank_le_of_trace_form_orthogonal {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (ψ₀ : A →ₗ[k] k)
    (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0) (I J : Submodule k A) (hIJ : ∀ x ∈ I, ∀ y ∈ J, ψ₀ (x * y) = 0) :
    Module.finrank k I + Module.finrank k J ≤ Module.finrank k A := by
  sorry

end DiazModulus
