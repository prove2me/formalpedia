-- Prove2me | Theorems.hex_75.hex_86.Thm_QACTC0_corollary_8
-- name    : QACTC0.corollary_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:16:02.938745+00:00
-- url     : https://prove2.me/theorems/7586c4b0-b4e9-54cd-9119-2b423e89a4c8
-- title:
--   Corollary 8 — exact nekomata by constant-depth QAC circuits of size $O(2^n)$
-- statement:
--   **Corollary 8.** There are a depth $D$ and a constant $K$ such that for every $n\ge1$ some depth-$D$ QAC circuit on at most $K\cdot2^n$ qubits exactly prepares an $n$-qubit nekomata from $|0\cdots0\rangle$: its output is, up to a global phase, $\frac1{\sqrt2}(|0^n\rangle|\eta_0\rangle+|1^n\rangle|\eta_1\rangle)$ on some $n$ target qubits, with unit vectors $\eta_0,\eta_1$ on the remaining qubits.
--
--   Differences from the source:
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: size $O(2^n)$ (gates plus qubits) → at most $K\cdot2^n$ qubits at a fixed depth $D$; reason: a depth-$D$ circuit on $q$ qubits has at most $(2D+1)q$ gates
--   - encoding: exactly prepares a nekomata (up to the order of the qubits, p. 10) → the published `GeoQAC.IsNekomataApprox 1` with a free target placement `tgt`; reason: squared overlap $1$ with a unit nekomata is equality up to a phase, which $\eta_0,\eta_1$ absorb
--   - encoding: $n$ unrestricted → $n\ge1$; reason: a nekomata has $n\ge1$ target qubits
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Corollary 8, p. 11

import Mathlib
import Definitions.hex_df.hex_a2.Def_GeoQAC_IsNekomataApprox

set_option autoImplicit false
open GeoQAC

namespace QACTC0

/-- **Corollary 8** (arXiv:2601.03243v1, p. 11). There is a constant-depth `O(2^n)`-size QAC circuit
which exactly prepares an `n`-qubit nekomata: one depth `D` and one constant `K` such that for every
`n ≥ 1` some depth-`D` QAC circuit on `q ≤ K·2^n` qubits prepares exactly (published
`GeoQAC.IsNekomataApprox 1`) a nekomata `(|0^n⟩|η₀⟩ + |1^n⟩|η₁⟩)/√2` on targets `tgt` from
`|0…0⟩`. With `D` fixed, the qubit bound bounds the gates (at most `(2D+1)q`). -/
theorem corollary_8 :
    ∃ D K : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (tgt : Fin n ↪ Fin q),
        q ≤ K * 2 ^ n ∧ IsNekomataApprox 1 C tgt := by sorry

end QACTC0
