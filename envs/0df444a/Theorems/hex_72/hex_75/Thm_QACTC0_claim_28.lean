-- Prove2me | Theorems.hex_72.hex_75.Thm_QACTC0_claim_28
-- name    : QACTC0.claim_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:47.285005+00:00
-- url     : https://prove2.me/theorems/72754537-0570-5fdc-90b2-f2d30b1634f1
-- title:
--   Claim 28 (proof of Theorem 27) — the parallel W test on $|x\rangle|W_x\rangle^{\otimes m}$
-- statement:
--   **Claim 28.** (i) There are a depth $D$ and a constant $K$ such that for all $n,m\ge1$ some depth-$D$ QAC circuit on the registers $x$ ($n$ qubits), $m$ W-registers ($n$ qubits each) and $a\le K((n+1)m)^K$ ancillas, applied to $|\phi_x\rangle|0^a\rangle$ with $|\phi_x\rangle=|x\rangle|W_x\rangle^{\otimes m}$, outputs $1$ with probability $1$ if $\mathrm{EX}_{n/2}(x)=1$, and outputs $0$ with probability at least $1-(1-1/n^2)^m$ if $\mathrm{EX}_{n/2}(x)=0$. (ii) For $1\le n$ and $m\le n^2$, $m/(2n^2)\le1-(1-1/n^2)^m\le m/n^2$; in particular $1-(1-1/n^2)^m=\Theta(\mathrm{polylog}(n)/n)$ at the paper's $m=n\cdot\mathrm{polylog}(n)$.
--
--   Differences from the source:
--   - generalization: $m=n\cdot\mathrm{polylog}(n)$ → every $m\ge1$, with size polynomial in $n\cdot m$; reason: specializes to the paper's $m$
--   - reading: $1-(1-1/n^2)^m=\mathrm{polylog}(n)/n$ → $m/(2n^2)\le1-(1-1/n^2)^m\le m/n^2$ for $m\le n^2$; reason: the printed evaluation is an order-of-magnitude equality at $m=n\cdot\mathrm{polylog}(n)$; the two-sided bound says $1-(1-1/n^2)^m=\Theta(m/n^2)$, which is $\mathrm{polylog}(n)/n$ there
--   - encoding: $\mathrm{EX}_{n/2}(x)=1$ → $2|x|=n$; reason: for odd $n$, $\mathrm{EX}_{n/2}\equiv0$; avoids natural-number division
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Claim 28 (proof of Theorem 27), p. 24

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_67.hex_ed.Def_QACTC0_WStates

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Claim 28** (proof of Theorem 27; arXiv:2601.03243v1, p. 24). A constant-depth polynomial-size
QAC circuit, on `|φ_x⟩ = |x⟩|W_x⟩^{⊗m}` (and `|0⟩` ancillas), always outputs `1` if `EX_{n/2}(x) = 1`
(`2|x| = n`), and outputs `0` with probability at least `1 − (1 − 1/n²)^m` otherwise; and
`m/(2n²) ≤ 1 − (1 − 1/n²)^m ≤ m/n²` for `m ≤ n²` (the printed evaluation `= polylog(n)/n` at
`m = n·polylog(n)`, two-sided). Stated for every `m ≥ 1`, size polynomial in `n·m`. -/
theorem claim_28 :
    (∃ D K : ℕ, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ∃ (a : ℕ) (C : QACCircuit ((Fin n ⊕ (Fin m × Fin n)) ⊕ Fin a) D)
        (out : (Fin n ⊕ (Fin m × Fin n)) ⊕ Fin a),
        a ≤ K * ((n + 1) * m) ^ K ∧ ∀ x : Fin n → Bool,
          (2 * hammingWeight x = n →
            probOut C.matrix out (padZeros (phiState n m x)) true = 1) ∧
          (2 * hammingWeight x ≠ n →
            1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ≤
              probOut C.matrix out (padZeros (phiState n m x)) false)) ∧
    (∀ n m : ℕ, 1 ≤ n → m ≤ n ^ 2 →
      (m : ℝ) / (2 * (n : ℝ) ^ 2) ≤ 1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ∧
        1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ≤ (m : ℝ) / (n : ℝ) ^ 2) := by sorry

end QACTC0
