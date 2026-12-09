-- Prove2me | Theorems.hex_68.hex_bd.Thm_DiazModulus_mem_of_forall_dual_apply_eq_zero
-- name    : DiazModulus.mem_of_forall_dual_apply_eq_zero
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:48.456903+00:00
-- url     : https://prove2.me/theorems/68bd3419-5790-5fae-bf34-7176402ccce9
-- title:
--   Biduality in k[X]: if every linear form vanishing on a subspace W vanishes on g, then g ∈ W
-- statement:
--   Let $k$ be a field, $W \subseteq k[X]$ a $k$-subspace and $g \in k[X]$. If $\psi(g) = 0$ for every $k$-linear form $\psi : k[X] \to k$ vanishing on $W$, then $g \in W$.
-- source:
--   Standard linear algebra; used in Step 3 of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026) (the forms vanishing on F² vanish on w·P_{2m−ρ}, so w·P_{2m−ρ} ⊆ F²). Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Biduality in `k[X]`: if every linear form killing `W` kills `g`, then `g ∈ W`. -/
theorem mem_of_forall_dual_apply_eq_zero {k : Type*} [Field k] (W : Submodule k k[X]) (g : k[X])
    (h : ∀ ψ : k[X] →ₗ[k] k, (∀ f ∈ W, ψ f = 0) → ψ g = 0) : g ∈ W := by
  sorry

end DiazModulus
