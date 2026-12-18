-- Prove2me | Theorems.hex_b7.hex_26.Thm_BPQMLDPC_coefficient_uniform_bounds
-- name    : BPQMLDPC.coefficient_uniform_bounds
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:17.542654+00:00
-- url     : https://prove2.me/theorems/b7266919-bdaf-5539-be3c-f92ae060311c
-- title:
--   Coefficient-uniform node bounds — the $d$-fold bounds hold for all nonzero factors $a_1,\dots,a_d$
-- statement:
--   Let $q$ be prime, $d\ge1$, $W_1,\dots,W_d\in M_q$ and $a_1,\dots,a_d\in\mathbb F_q\setminus\{0\}$. Then
--   $$F\big(W_1^{(a_1)}\circledast\cdots\circledast W_d^{(a_d)}\big)\le(q-1)^{d-1}\prod_iF(W_i),\qquad1+(q-1)F\big(W_1^{(a_1)}\boxplus\cdots\boxplus W_d^{(a_d)}\big)\le\prod_i\big(1+(q-1)F(W_i)\big),$$
--   the right-hand sides involving the unmultiplied channels, so the bounds are uniform in the factors.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: W_1^{(a_1)} ⊛ ⋯ ⊛ W_d^{(a_d)} and W_1^{(a_1)} ⊞ ⋯ ⊞ W_d^{(a_d)} → `bitFold` and the right fold `checkFold` of the channels `mulChan (W i) (a i)`; reason: as in Lemma 25; multiplication applied to the whole channel equals componentwise multiplication
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Section 5.1, display after Lemma 25, p. 23

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Section 5.1, p. 23 (display after Lemma 25): for `W_1, …, W_d ∈ M_q`
(`d = n + 1`) and nonzero factors `a_1, …, a_d`,
`F(W_1^{(a_1)} ⊛ ⋯ ⊛ W_d^{(a_d)}) ≤ (q − 1)^{d−1} Π_i F(W_i)` and
`1 + (q − 1)F(W_1^{(a_1)} ⊞ ⋯ ⊞ W_d^{(a_d)}) ≤ Π_i (1 + (q − 1)F(W_i))`: the bounds are uniform over
the factors. -/
theorem coefficient_uniform_bounds {q : ℕ} [NeZero q] (hq : q.Prime) (n : ℕ)
    {κ : Fin (n + 1) → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (W : (i : Fin (n + 1)) → ZMod q → Matrix (κ i) (κ i) ℂ) (hW : ∀ i, InMq (W i))
    (a : Fin (n + 1) → ZMod q) (ha : ∀ i, a i ≠ 0) :
    chanFid (bitFold fun i => mulChan (W i) (a i)) ≤ ((q : ℝ) - 1) ^ n * ∏ i, chanFid (W i) ∧
      1 + ((q : ℝ) - 1) * chanFid (checkFold n fun i => mulChan (W i) (a i)) ≤
        ∏ i, (1 + ((q : ℝ) - 1) * chanFid (W i)) := by sorry

end BPQMLDPC
