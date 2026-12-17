-- Prove2me | Theorems.hex_51.hex_6b.Thm_WilliamsSSE_primitive_separation
-- name    : WilliamsSSE.primitive_separation
-- status  : Open
-- author  : @username
-- created : 2026-12-17T12:33:17.433379+00:00
-- url     : https://prove2.me/theorems/516b6e14-2743-5048-86ff-71a0f9243648
-- title:
--   A primitive $7\times7$ counterexample to the converse
-- statement:
--   A square nonnegative integer matrix is primitive when some positive power has every entry strictly positive. There exist two such matrices of order seven satisfying
--
--   $$
--   \exists A,B\in\mathbb N^{7\times7},\quad
--   A,B\ \text{primitive},\quad A\sim_{\mathrm{SE}}B,\quad A\not\sim_{\mathrm{SSE}}B.
--   $$
--
--   The powers witnessing primitivity may differ. All factors in both relations must have nonnegative integer entries, and no bound is placed on the length or intermediate orders of a proposed strong shift equivalence.
--
--   The example shows why the decidability of shift equivalence leaves a further problem even on primitive inputs.
-- source:
--   K. H. Kim and F. W. Roush, The Williams conjecture is false for irreducible subshifts, Ann. of Math. 149 (1999), https://arxiv.org/pdf/math/9907095, §7, pp. 553–555, “The counterexample”, with the explicit seven-by-seven matrices on p. 554.

import Definitions.hex_1e.hex_86.Def_WilliamsSSE_Matrices

set_option autoImplicit false

namespace WilliamsSSE

theorem primitive_separation :
    ∃ A B : Matrix (Fin 7) (Fin 7) ℕ,
      (∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (A ^ k) i j) ∧
      (∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (B ^ k) i j) ∧
      ShiftEquivalent ⟨7, A⟩ ⟨7, B⟩ ∧ ¬ SSE ⟨7, A⟩ ⟨7, B⟩ := by sorry

end WilliamsSSE
