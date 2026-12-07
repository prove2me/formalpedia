-- Prove2me | Theorems.hex_9f.hex_ec.Thm_TransvCZAlmostGood_corollary_5_7
-- name    : TransvCZAlmostGood.corollary_5_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:40.152228+00:00
-- url     : https://prove2.me/theorems/9fec7f17-d2df-5083-b57c-0a46e757050c
-- title:
--   Corollary 5.7 — qLDPC codes $[[N,\Theta(N),\Theta(N/(\log N)^2)]]$ with a nontrivial transversal logical CCZ
-- statement:
--   There exist $[[N,\Theta(N),\Theta(N/(\log N)^2)]]$ quantum LDPC codes that support nontrivial transversal logical $CCZ$ gates: an infinite family of triples of qubit CSS codes with bounded-weight parity checks, $N$ total physical qubits ($N\to\infty$), $\Theta(N)$ logical qubits, every block of distance $\Theta(N/(\log N)^2)$, and a transversal set of $CCZ$ gates (one qubit per block per gate) that preserves the joint code space and acts on it nontrivially.
--
--   This is the $r=3$ case of the first bullet of Theorem 1.1.
--
--   Differences from the source:
--   - reading: [[N, Θ(N), Θ(f(N))]] codes supporting a gate on r code blocks → N = total qubits of the r blocks, each block ≥ cN qubits; K = total logical qubits with cN ≤ K ≤ CN; every block has distance (and for qLTCs soundness) between c·f and C·f; LDPC weights ≤ w for every block; reason: the proof gives one block with Θ(N) logical qubits and the others with Ω(1) and states "the rate of the combined blocks is still constant" ((5.70)–(5.71), p. 41)
--   - encoding: codes over F_q (q = 2^s), parameters over F_2 by restriction of scalars; log N → binary CSS codes (parity-check matrices over ZMod 2); natural logarithm; reason: the qubits are the F_2-coordinates (Definition 2.13); Θ is insensitive to the base of the logarithm
--   - reading: supports a nontrivial transversal logical C^{r-1}Z gate → a set of C^{r-1}Z gates, one qubit per block per gate, each qubit in at most one gate, preserving the joint code space and not acting on it as a scalar; reason: the standard meaning; (2.23) and Lemma 5.6 (p. 7, 42)
--   - encoding: Θ(·) along a code family → ∃ c, C > 0 (depending only on r) before the family, ∃ uniform weight bound w, a sequence of codes with strictly increasing N; reason: two-sided Θ as printed; "family" = infinitely many N
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Corollary 5.7, p. 42

import Mathlib
import Definitions.hex_3b.hex_ca.Def_TransvCZAlmostGood_CSSCode

namespace TransvCZAlmostGood

/-- Corollary 5.7: there exist `[[N, Θ(N), Θ(N/(log N)^2)]]` qLDPC codes that support nontrivial
transversal logical `CCZ` gates. -/
theorem corollary_5_7 : QLDPCFamilyWithGate 3 2 := by sorry

end TransvCZAlmostGood
