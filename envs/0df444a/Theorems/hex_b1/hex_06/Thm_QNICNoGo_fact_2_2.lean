-- Prove2me | Theorems.hex_b1.hex_06.Thm_QNICNoGo_fact_2_2
-- name    : QNICNoGo.fact_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:19.978317+00:00
-- url     : https://prove2.me/theorems/b106e3f1-6bf6-5fb1-83c4-e7de21214364
-- title:
--   Fact 2.2: $\|N\|_\diamond=\|\mathrm{Tr}_C\circ N\|_\diamond$ for completely positive $N$
-- statement:
--   Let $N:L(A)\to L(B\otimes C)$ be completely positive. Then tracing out an output register does not change its diamond norm:
--   $$\|N\|_\diamond=\|\mathrm{Tr}_C\circ N\|_\diamond.$$
--   This transfers bounds between maps with and without an auxiliary classical output (Corollary 4.1).
--
--   Differences from the source: none.
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Fact 2.2, p. 8

import Definitions.hex_1b.hex_fb.Def_QNICNoGo_Linear

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Fact 2.2** (p. 8). If `N : L(A) → L(B ⊗ C)` is completely positive, then
`‖N‖⋄ = ‖Tr_C ∘ N‖⋄`. -/
theorem fact_2_2 {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (N : LMap a (b × c)) (hN : IsCP N) :
    dnorm N = dnorm (ptr2 ∘ₗ N) := by sorry

end QNICNoGo
