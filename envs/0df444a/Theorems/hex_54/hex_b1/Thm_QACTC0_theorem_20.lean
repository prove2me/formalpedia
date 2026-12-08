-- Prove2me | Theorems.hex_54.hex_b1.Thm_QACTC0_theorem_20
-- name    : QACTC0.theorem_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:29.393651+00:00
-- url     : https://prove2.me/theorems/54b1ae68-7aed-5996-898f-996fa0d4dc57
-- title:
--   Theorem 20 — symmetric functions from $r(n+1)^3$ copies with completeness $1$ and soundness $2^{-\Omega(r)}$
-- statement:
--   **Theorem 20.** There is an absolute constant $c>0$ such that for every integer $r\ge1$ there are a depth $D$ and a constant $K$ with the following property. For every $n$ and every symmetric $f:\{0,1\}^n\to\{0,1\}$ some depth-$D$ QAC circuit on at most $K(n+1)^K$ qubits, given $m=r(n+1)^3$ identical copies of $x$, always outputs $1$ if $f(x)=1$, and outputs $0$ with probability at least $1-2^{-cr}$ if $f(x)=0$.
--
--   Differences from the source:
--   - generalization: $f$ an arbitrary symmetric function; a constant-depth polynomial-size circuit for it → one depth $D$ and one $K$ (depending on $r$ only) for every $n$ and every symmetric $f$ on $n$ bits; reason: specializes to each family of symmetric functions
--   - encoding: soundness $2^{-\Omega(r)}$ → $2^{-cr}$ with $c>0$ chosen before $r$ and $n$; reason: the meaning of $\Omega$
--   - encoding: given $m$ identical copies $|x,x,\dots,x\rangle$ → input $(j,i)\mapsto x_i$ on `Fin m × Fin n` (`copies m x`), correctness required on such inputs only; reason: the paper's promise (p. 16); the total version is the lift $f^{\uparrow m}$
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size (gates plus qubits) → at most $K(n+1)^K$ qubits at a fixed depth $D$; reason: a depth-$D$ circuit on $q$ qubits has at most $(2D+1)q$ gates, so the bounds are equivalent
--   - encoding: input $|x\rangle|0^a\rangle|0\rangle$, the last qubit measured → inputs at an injective placement `inp`, $|0\rangle$ on all other qubits, any output qubit `out`; reason: the order of the qubits is immaterial
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Theorem 20, p. 16

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_97.hex_91.Def_QACTC0_BoolFns

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Theorem 20** (arXiv:2601.03243v1, p. 16). Let `f : {0,1}^n → {0,1}` be symmetric. For every
integer `r ≥ 1` there is a constant-depth polynomial-size QAC circuit which, on `m = r·(n+1)³`
identical copies of `x`, always outputs `1` if `f(x) = 1` and outputs `0` with probability at least
`1 − 2^{−Ω(r)}` if `f(x) = 0`. The `Ω`-constant `c > 0` is absolute; depth `D` and size constant `K`
depend on `r` only (one pair for every `n` and every symmetric `f` on `n` bits). -/
theorem theorem_20 :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∃ D K : ℕ, ∀ n : ℕ,
      ∀ f : (Fin n → Bool) → Bool, IsSymmetric f →
        ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin (r * (n + 1) ^ 3) × Fin n ↪ Fin q)
          (out : Fin q),
          q ≤ K * (n + 1) ^ K ∧ ∀ x : Fin n → Bool,
            (f x = true → outputProb C inp out (copies _ x) true = 1) ∧
            (f x = false → 1 - (2 : ℝ) ^ (-(c * r)) ≤ outputProb C inp out (copies _ x) false) := by sorry

end QACTC0
