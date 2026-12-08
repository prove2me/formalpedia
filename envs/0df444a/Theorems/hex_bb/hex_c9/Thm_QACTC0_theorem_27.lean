-- Prove2me | Theorems.hex_bb.hex_c9.Thm_QACTC0_theorem_27
-- name    : QACTC0.theorem_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:28.213901+00:00
-- url     : https://prove2.me/theorems/bbc915a3-3739-591d-8505-2c3add82ac5b
-- title:
--   Theorem 27 — single-copy test for $\mathrm{EX}_{n/2}$: completeness $1-2^{-\mathrm{polylog}(n)}$, rejection $\mathrm{polylog}(n)/n$
-- statement:
--   **Theorem 27.** For every exponent $c$ there are a depth $D$, a constant $K$ and a threshold $N$ such that for every $n\ge N$ some depth-$D$ QAC circuit on at most $K(n+1)^K$ qubits, on input $x\in\{0,1\}^n$ with $|0\rangle$ ancillas, outputs $1$ with probability at least $1-2^{-(\log_2 n)^c}$ if $\mathrm{EX}_{n/2}(x)=1$, and outputs $0$ with probability at least $(\log_2 n)^c/n$ if $\mathrm{EX}_{n/2}(x)=0$.
--
--   Differences from the source:
--   - reading: $\mathrm{polylog}(n)$ and $2^{-\mathrm{polylog}(n)}$ → every prescribed $(\log_2 n)^c$ and $2^{-(\log_2 n)^c}$ (one statement per exponent), for all $n\ge N$; reason: the paper does not fix the exponents; the proof leaves them free and the corollaries need the strong reading; for small $n$ the bound $(\log n)^c/n$ exceeds $1$
--   - encoding: $\mathrm{EX}_{n/2}(x)=1$ → $2|x|=n$; reason: for odd $n$, $\mathrm{EX}_{n/2}\equiv0$; avoids natural-number division
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size (gates plus qubits) → at most $K(n+1)^K$ qubits at a fixed depth $D$; reason: a depth-$D$ circuit on $q$ qubits has at most $(2D+1)q$ gates, so the bounds are equivalent
--   - encoding: input $|x\rangle|0^a\rangle|0\rangle$, the last qubit measured → inputs at an injective placement `inp`, $|0\rangle$ on all other qubits, any output qubit `out`; reason: the order of the qubits is immaterial
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Theorem 27, p. 23

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_4b.hex_e3.Def_GeoQAC_Supplement_hammingWeight

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Theorem 27** (arXiv:2601.03243v1, p. 23). For every `n` there is a constant-depth
polynomial-size QAC circuit that outputs `1` with probability at least `1 − 2^{−polylog(n)}` if
`EX_{n/2}(x) = 1` and outputs `0` with probability at least `polylog(n)/n` if `EX_{n/2}(x) = 0`.
Both polylogs are every prescribed `(log₂ n)^c`, for all `n ≥ N`. -/
theorem theorem_27 (c : ℕ) :
    ∃ D K N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin n ↪ Fin q) (out : Fin q),
        q ≤ K * (n + 1) ^ K ∧ ∀ x : Fin n → Bool,
          (2 * hammingWeight x = n →
            1 - (2 : ℝ) ^ (-(Real.logb 2 n ^ c)) ≤ outputProb C inp out x true) ∧
          (2 * hammingWeight x ≠ n →
            Real.logb 2 n ^ c / n ≤ outputProb C inp out x false) := by sorry

end QACTC0
