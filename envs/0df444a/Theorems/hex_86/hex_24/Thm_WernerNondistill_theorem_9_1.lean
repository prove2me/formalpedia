-- Prove2me | Theorems.hex_86.hex_24.Thm_WernerNondistill_theorem_9_1
-- name    : WernerNondistill.theorem_9_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:46.563842+00:00
-- url     : https://prove2.me/theorems/8624d4a8-e722-5516-99f8-cc09bdc84d3e
-- title:
--   Theorem 9.1 — complement-pair lower bound $q_k(-a,C)\ge p_k(a)\|C\|_2^2$
-- statement:
--   Let $k\ge2$, $0\le a\le\frac12$, $H_1,\dots,H_k$ finite-dimensional (arbitrary dimensions) and $C\in L(H_1\otimes\cdots\otimes H_k)$ with $\mathrm{rank}C\le2$. Then
--   $$q_k(-a,C)\ge p_k(a)\|C\|_2^2,$$
--   with $p_k$ given by (85) for odd $k$ and (86) for even $k$.
--
--   Differences from the source:
--   - encoding: H_i finite-dimensional → H_i = ℂ^{ι i} for arbitrary finite index types; reason: Lean convention; all finite dimensions
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Theorem 9.1, p. 16

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Theorem 9.1, p. 16: "(Complement-pair lower bound). Let `k ≥ 2`, let `0 ≤ a ≤ 1/2`, and let
`C ∈ L(H1 ⊗ ⋯ ⊗ Hk)` have rank at most two. Then `q_k(−a, C) ≥ p_k(a) ‖C‖₂²` (88)."

Local dimensions arbitrary (Section 2.2).
-/

open Matrix

namespace WernerNondistill

/-- **Theorem 9.1** (complement-pair lower bound). For `k ≥ 2`, `0 ≤ a ≤ 1/2` and
`C ∈ L(H1 ⊗ ⋯ ⊗ Hk)` of rank at most two, `q_k(−a, C) ≥ p_k(a) ‖C‖₂²`. -/
theorem theorem_9_1 (k : ℕ) (hk : 2 ≤ k) {ι : Fin k → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hC : C.rank ≤ 2) :
    pPoly k a * frobSq C ≤ qForm (-a) C := by sorry

end WernerNondistill
