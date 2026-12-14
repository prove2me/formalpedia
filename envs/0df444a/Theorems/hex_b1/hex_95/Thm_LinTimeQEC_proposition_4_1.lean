-- Prove2me | Theorems.hex_b1.hex_95.Thm_LinTimeQEC_proposition_4_1
-- name    : LinTimeQEC.proposition_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:10.079821+00:00
-- url     : https://prove2.me/theorems/b195f24a-050b-5c38-a555-18d58778c0a9
-- title:
--   Proposition 4.1 (p. 17): Q_k has n_k message qubits, block length n_k/R and rate R
-- statement:
--   In the setting of Section 4.3 ($r^{(1)},r^{(2)}\in(0,1)$, $R=1+1/r^{(2)}-1/(r^{(1)}r^{(2)})>0$, $n_k=n_0(r^{(1)}/(1-r^{(1)}))^k$, $Q_0$ with $n_0$ message qubits and block length $n_0/R$, $R^{(1)}_k$ with $n_k$ message qubits and rate $r^{(1)}$, $R^{(2)}_k$ of rate $r^{(2)}$, $Q_k$ the concatenation of $R^{(1)}_k$, $Q_{k-1}$, $R^{(2)}_k$), for all $k\ge0$ the code $Q_k$ has $n_k$ message qubits and block length $n_k/R$ (hence rate $R$).
--
--   Differences from the source:
--   - encoding: the sizes n_k = n_0 (r⁽¹⁾/(1−r⁽¹⁾))^k and the codes of Section 4.3 (implicitly integral) → n_k natural numbers satisfying the real identity; the concatenation as injective qubit embeddings with the stated identifications (LinTimeQEC.ConcatFamily); reason: Section 4.3 presupposes integral sizes; no instance with non-integral sizes exists
-- source:
--   arXiv:2603.04543v2, Proposition 4.1, p. 17

import Mathlib
import Definitions.hex_36.hex_f4.Def_LinTimeQEC_Code
import Definitions.hex_e6.hex_a3.Def_LinTimeQEC_Concat

set_option autoImplicit false

namespace LinTimeQEC

/-- **Proposition 4.1** (arXiv:2603.04543v2, p. 17). In the setting of Section 4.3, for all
`k ≥ 0`, `Q_k` is a code with `n_k` message qubits and block length `n_k / R`, so rate `R`. -/
theorem proposition_4_1 (r1 r2 : ℝ) (n0 : ℕ) (n : ℕ → ℕ) (Q R1 R2 : ℕ → EncodedCode)
    (hfam : ConcatFamily r1 r2 n0 n Q R1 R2) (k : ℕ) :
    (Q k).K = n k ∧ ((Q k).N : ℝ) = n k / concatRate r1 r2 := by sorry

end LinTimeQEC
