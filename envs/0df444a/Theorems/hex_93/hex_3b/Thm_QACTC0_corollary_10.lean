-- Prove2me | Theorems.hex_93.hex_3b.Thm_QACTC0_corollary_10
-- name    : QACTC0.corollary_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:17.634247+00:00
-- url     : https://prove2.me/theorems/933b47e3-4d51-5682-b8cb-b29c55be27b7
-- title:
--   Corollary 10 — exact fanout $F_{\log^d n}$ in constant-depth polynomial-size QAC
-- statement:
--   **Corollary 10.** For every constant $d\ge1$ there are a depth $D$ and a constant $K$ such that for every $n$ and every $m\le(\log_2 n)^d$ some depth-$D$ QAC circuit on at most $K(n+1)^K$ qubits exactly computes the fanout $F_m$: with a control qubit $c$ and target qubits $t_1,\dots,t_m$, it maps $|b\rangle_c|x\rangle_t|0\cdots0\rangle\mapsto|b\rangle_c|x\oplus b^m\rangle_t|0\cdots0\rangle$ for all $b\in\{0,1\}$, $x\in\{0,1\}^m$.
--
--   Differences from the source:
--   - generalization: fanout of width $\log^d(n)$ → every width $m\le(\log_2 n)^d$; reason: contains $m=\lfloor\log_2^d n\rfloor$; a narrower fanout is a wider one with idle targets
--   - reading: $\log$ → $\log_2$; reason: the paper fixes no base; base 2 makes $F_{\log n}$ the fanout on the number of bits of $n$, the size the shrinking argument of p. 12 produces from Corollary 8
--   - encoding: exactly computes $F_m$ → `IsExactFanout`: exact map on basis states with clean $|0\rangle$ ancillas, no global phase; reason: a constant global phase can be removed by a one-qubit gate on a clean ancilla
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size (gates plus qubits) → at most $K(n+1)^K$ qubits at a fixed depth $D$; reason: a depth-$D$ circuit on $q$ qubits has at most $(2D+1)q$ gates, so the bounds are equivalent
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Corollary 10, p. 12

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Corollary 10** (arXiv:2601.03243v1, p. 12). For every constant `d ≥ 1` there is a
constant-depth `poly(n)`-size QAC circuit which exactly computes `F_{log^d n}`: one depth `D` and
one `K` such that for every `n` and every width `m ≤ (log₂ n)^d` some depth-`D` QAC circuit on
`q ≤ K(n+1)^K` qubits maps `|b⟩_ctl|x⟩_tg|0…0⟩` to `|b⟩_ctl|x ⊕ b^m⟩_tg|0…0⟩` for all `b, x`. -/
theorem corollary_10 (d : ℕ) (hd : 1 ≤ d) :
    ∃ D K : ℕ, ∀ n m : ℕ, (m : ℝ) ≤ Real.logb 2 n ^ d →
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (ctl : Fin q) (tg : Fin m ↪ Fin q),
        q ≤ K * (n + 1) ^ K ∧ IsExactFanout C ctl tg := by sorry

end QACTC0
