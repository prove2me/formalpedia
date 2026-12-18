-- Prove2me | Theorems.hex_4f.hex_93.Thm_BPQMLDPC_lemma_25
-- name    : BPQMLDPC.lemma_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:16.919741+00:00
-- url     : https://prove2.me/theorems/4f93156a-e9fe-53c1-b71f-04d903227ccd
-- title:
--   Lemma 25 — $d$-fold bounds $F(\circledast_iW_i)\le(q-1)^{d-1}\prod_iF(W_i)$ and $1+(q-1)F(\boxplus_iW_i)\le\prod_i(1+(q-1)F(W_i))$
-- statement:
--   Let $q$ be prime, $d\ge1$ and $W_1,\dots,W_d\in M_q$ (each with its own output space). Then
--   $$F(W_1\circledast\cdots\circledast W_d)\le(q-1)^{d-1}\prod_{i=1}^dF(W_i),\qquad 1+(q-1)F(W_1\boxplus\cdots\boxplus W_d)\le\prod_{i=1}^d\big(1+(q-1)F(W_i)\big).$$
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: W_1 ⊛ … ⊛ W_d → `bitFold W`, l ↦ ⊗_i W_i(l) on ⊗_i ℂ^{κ_i}; reason: bit-node combining is associative up to the order of tensor factors, which does not change F
--   - encoding: W_1 ⊞ … ⊞ W_d → `checkFold`, the right fold W_1 ⊞ (W_2 ⊞ (⋯ ⊞ W_d)) with registers relabelled as ⊗_i ℂ^{κ_i}; reason: the bracketing used in the proof (p. 23); relabelling basis vectors does not change F
--   - encoding: d ≥ 1 channels → d = n + 1, channels indexed by Fin (n + 1); reason: same instances
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Lemma 25, p. 23

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Lemma 25, p. 23: for `W_1, …, W_d ∈ M_q` (`d = n + 1 ≥ 1`),
`F(W_1 ⊛ ⋯ ⊛ W_d) ≤ (q − 1)^{d−1} Π_i F(W_i)` and
`1 + (q − 1)F(W_1 ⊞ ⋯ ⊞ W_d) ≤ Π_i (1 + (q − 1)F(W_i))`, the d-fold check node being the binary
check node of Definition 11 folded from the right as in the proof. -/
theorem lemma_25 {q : ℕ} [NeZero q] (hq : q.Prime) (n : ℕ) {κ : Fin (n + 1) → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (W : (i : Fin (n + 1)) → ZMod q → Matrix (κ i) (κ i) ℂ) (hW : ∀ i, InMq (W i)) :
    chanFid (bitFold W) ≤ ((q : ℝ) - 1) ^ n * ∏ i, chanFid (W i) ∧
      1 + ((q : ℝ) - 1) * chanFid (checkFold n W) ≤ ∏ i, (1 + ((q : ℝ) - 1) * chanFid (W i)) := by sorry

end BPQMLDPC
