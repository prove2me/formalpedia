-- Prove2me | Theorems.hex_86.hex_c7.Thm_RandomDimReduction_Channel_exists_unitaryCircuit
-- name    : RandomDimReduction.Channel.exists_unitaryCircuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:05:47.327591+00:00
-- url     : https://prove2.me/theorems/86c7b946-517b-576d-8a54-0b8acc8f2e21
-- title:
--   Exact finite-qubit synthesis with clean ancillas and a counted size bound
-- statement:
--   For every positive integer $n$ and every unitary $U$ on $n$ qubits, there is a circuit using arbitrary one- and two-qubit unitary gates, with ancillas initialized and returned to zero, whose output wires retain their original order and whose size, counting gates and wires, satisfies
--
--   $$|C|\le n+(267n+195)(4^n+2^n).$$
--
--   On every complex operator $X$, its channel is exactly $X\mapsto UXU^\dagger$. This synthesis bound is polynomial in the local Hilbert-space dimension, and thus supports the synthesis of logarithmic-size local registers in the dimension-reduction construction.
-- source:
--   Supporting elementary-gate synthesis for Lowe–Tan, Random dimension reduction and learning symmetric properties of quantum states, STOC 2027 submission #994, §5.1–5.2, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/994.pdf; QR/two-level synthesis as in Nielsen–Chuang, Quantum Computation and Quantum Information, §4.5.1. The explicit bound is derived for the mission’s gate-and-wire counting convention.

import Definitions.hex_25.hex_26.Def_RandomDimReduction_Channel_Circuits
open Matrix RandomDimReduction.Channel
open scoped ComplexConjugate

theorem RandomDimReduction.Channel.exists_unitaryCircuit {n : ℕ} (hn : 0 < n) (U : Matrix.unitaryGroup (Bits n) ℂ) :
    ∃ C : Circuit n n,circuitSize C ≤ n+(267*n+195)*((2^n)^2+2^n) ∧
      (∀ i,(C.output i).val=i.val) ∧
      (circuitUnitary C*inputEmbedding C=inputEmbedding C*(U : Op (Bits n))) ∧
      ∀ X : Op (Bits n),circuitChannel C X=(U : Op (Bits n))*X*(U : Op (Bits n))ᴴ := by sorry
