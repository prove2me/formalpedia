-- Prove2me | Theorems.hex_51.hex_ac.Thm_TransducerLCU_lemma_3_4
-- name    : TransducerLCU.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:02.907656+00:00
-- url     : https://prove2.me/theorems/51ac2908-26e1-5ec4-971f-5cf24f3b8078
-- title:
--   Lemma 3.4 (reuse error identity) — $V-P_N=E\,G_N(T)\,\Gamma$
-- statement:
--   Let $S=[D,E;B,T]$ be a transducer with action $V$ and catalyst map $\Gamma$, and let $N\ge1$. Let $P_N$ be the upper-left block of the length-$N$ finite reuse circuit. It is computed by the recursion (88)/(91): $q_0=0$, $o_j=D\psi/\sqrt N+Eq_j$, $q_{j+1}=B\psi/\sqrt N+Tq_j$, $P_N\psi=\frac1{\sqrt N}\sum_{j<N}o_j$. Then
--   $$V-P_N=E\,G_N(T)\,\Gamma,\qquad G_N(z)=\frac1N\sum_{k=0}^{N-1}z^k.$$
--
--   Differences from the source:
--   - encoding: length-N reuse circuit (N ≥ 1 implicit: log N ancilla qubits) → hypothesis 1 ≤ N; reason: a reuse circuit of length 0 is not defined (P_N divides by √N)
--   - encoding: finite-dimensional Hilbert spaces / qubit registers, operators, spectral norm → coordinate spaces over finite index types (any dimension), complex matrices, the L2 operator norm (Matrix.Norms.L2Operator); reason: Lean convention; same instances (s qubits is the index type Fin (2^s))
-- source:
--   arXiv:2609.40073v1, Lemma 3.4, p. 22

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_e8.hex_a0.Def_TransducerLCU_FiniteReuse

open Matrix

namespace TransducerLCU

/-- **Lemma 3.4** (Reuse error identity; arXiv:2609.40073v1, p. 22). Let `S = [D, E; B, T]` be a
transducer with action `V` and catalyst map `Γ`, and let `P_N` be the upper-left block of the
length-`N` finite reuse circuit, computed by the recursion (88)/(91)
(`q_0 = 0`, `o_j = Dψ/√N + E q_j`, `q_{j+1} = Bψ/√N + T q_j`, `P_N ψ = (1/√N) Σ_{j<N} o_j`).
Then for every `N ≥ 1`, `V − P_N = E G_N(T) Γ` with `G_N(z) = (1/N) Σ_{k=0}^{N−1} z^k`. -/
theorem lemma_3_4 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (V : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ)
    (hS : IsTransducer S V Γ) (N : ℕ) (hN : 1 ≤ N) :
    V - reuseP S N = eBlock S * reuseG (tBlock S) N * Γ := by sorry

end TransducerLCU
