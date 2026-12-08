-- Prove2me | Theorems.hex_d3.hex_4a.Thm_QACTC0_corollary_19
-- name    : QACTC0.corollary_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:28.473499+00:00
-- url     : https://prove2.me/theorems/d34a45c8-5f4a-5aae-ab8d-ac254344e8fb
-- title:
--   Corollary 19 — $\mathrm{EX}_k$ weakly decided in $\mathsf{QAC}^0$
-- statement:
--   **Corollary 19.** There are a depth $D$ and a constant $K$ such that for every $n$ and every $0\le k\le n$ some depth-$D$ QAC circuit on at most $K(n+1)^K$ qubits, on input $x\in\{0,1\}^n$ with $|0\rangle$ ancillas, outputs $1$ with probability $1$ if $\mathrm{EX}_k(x)=1$, and outputs $0$ with probability at least $1/n^2$ if $\mathrm{EX}_k(x)=0$.
--
--   Differences from the source:
--   - reading: for every integer $0\le k\le n$, a constant-depth polynomial-size circuit → one depth $D$ and one $K$ for every $n$ and every $k\le n$; reason: constants of a constant-depth polynomial-size statement are chosen before the instance (standing assumption, pp. 8–10); specializes to every fixed $k$ and every threshold function $k(n)\le n$
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size (gates plus qubits) → at most $K(n+1)^K$ qubits at a fixed depth $D$; reason: a depth-$D$ circuit on $q$ qubits has at most $(2D+1)q$ gates, so the bounds are equivalent
--   - encoding: input $|x\rangle|0^a\rangle|0\rangle$, the last qubit measured → inputs at an injective placement `inp`, $|0\rangle$ on all other qubits, any output qubit `out`; reason: the order of the qubits is immaterial
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Corollary 19, p. 16

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_97.hex_91.Def_QACTC0_BoolFns

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Corollary 19** (arXiv:2601.03243v1, p. 16). For every integer `0 ≤ k ≤ n`, `EX_k` can be weakly
decided in `QAC⁰`: a constant-depth polynomial-size QAC circuit always outputs `1` if
`EX_k(x) = 1`, and outputs `0` with probability at least `1/n²` if `EX_k(x) = 0`. One depth `D` and
one `K` serve every `n` and every `k ≤ n`. -/
theorem corollary_19 :
    ∃ D K : ℕ, ∀ n k : ℕ, k ≤ n →
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin n ↪ Fin q) (out : Fin q),
        q ≤ K * (n + 1) ^ K ∧ ∀ x : Fin n → Bool,
          (exFn n k x = true → outputProb C inp out x true = 1) ∧
          (exFn n k x = false → 1 / (n : ℝ) ^ 2 ≤ outputProb C inp out x false) := by sorry

end QACTC0
