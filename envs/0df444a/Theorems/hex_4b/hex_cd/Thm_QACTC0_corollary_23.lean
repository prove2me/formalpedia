-- Prove2me | Theorems.hex_4b.hex_cd.Thm_QACTC0_corollary_23
-- name    : QACTC0.corollary_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:22:57.893481+00:00
-- url     : https://prove2.me/theorems/4bcdcdf1-741e-59f2-8cff-621a40a3c42a
-- title:
--   Corollary 23 — for $f$ computed by symmetric-gate circuits, $f^{\uparrow m}$ in constant-depth QAC with error $2^{-\mathrm{poly}(n)}$
-- statement:
--   **Corollary 23.** Let $f=(f_n)$ be exactly computed by constant-depth polynomial-size classical circuits of symmetric gates. Then for every exponent $c$ there are copy numbers $1\le m(n)\le K(n+1)^K$, a depth $D$ and the constant $K$ such that for every $n$ some depth-$D$ QAC circuit on at most $K(n+1)^K$ qubits computes the lift $f_n^{\uparrow m(n)}$ with probability at least $1-2^{-n^c}$ on every input $X\in(\{0,1\}^n)^{m(n)}$.
--
--   Differences from the source:
--   - encoding: a Boolean function $f:\{0,1\}^n\to\{0,1\}$ in a constant-depth polynomial-size statement → a family `f : (n : ℕ) → (Fin n → Bool) → Bool`, constants chosen before $n$; reason: standing assumption of the paper (pp. 8–10); same instances
--   - encoding: a constant-depth polynomial-size classical circuit of symmetric gates → `InSymCircuits`: acyclic gate lists with unbounded fanin and fanout, every gate a symmetric Boolean function of its wires (constant gates of arity $0$ included), depth at most $d$ and at most $K(n+1)^K$ gates; reason: the paper's circuit model (pp. 8–9); a constant is a symmetric function of zero inputs
--   - reading: error $2^{-\mathrm{poly}(n)}$ → for every prescribed exponent $c$, error at most $2^{-n^c}$; reason: strong reading, as in Theorem 21
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size (gates plus qubits) → at most $K(n+1)^K$ qubits at a fixed depth $D$; reason: a depth-$D$ circuit on $q$ qubits has at most $(2D+1)q$ gates, so the bounds are equivalent
--   - encoding: input $|x\rangle|0^a\rangle|0\rangle$, the last qubit measured → inputs at an injective placement `inp`, $|0\rangle$ on all other qubits, any output qubit `out`; reason: the order of the qubits is immaterial
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Corollary 23, p. 17

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_48.hex_f5.Def_QACTC0_BoolCircuit

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Corollary 23** (arXiv:2601.03243v1, p. 17). If `f` is exactly computed by constant-depth
polynomial-size classical circuits of symmetric gates, then for some `m ≤ poly(n)` the lift
`f^{↑m}` is computed by constant-depth polynomial-size QAC circuits with error `2^{−poly(n)}`
(every prescribed exponent `c`). -/
theorem corollary_23 (f : (n : ℕ) → (Fin n → Bool) → Bool) (hf : InSymCircuits f) (c : ℕ) :
    ∃ (m : ℕ → ℕ) (D K : ℕ), ∀ n : ℕ, 1 ≤ m n ∧ m n ≤ K * (n + 1) ^ K ∧
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin (m n) × Fin n ↪ Fin q) (out : Fin q),
        q ≤ K * (n + 1) ^ K ∧ ∀ X : Fin (m n) → Fin n → Bool,
          1 - ((2 : ℝ) ^ (n ^ c))⁻¹ ≤ outputProb C inp out (blocks X) (lift (f n) X) := by sorry

end QACTC0
