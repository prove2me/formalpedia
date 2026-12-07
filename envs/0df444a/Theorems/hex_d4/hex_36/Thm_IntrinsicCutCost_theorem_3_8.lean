-- Prove2me | Theorems.hex_d4.hex_36.Thm_IntrinsicCutCost_theorem_3_8
-- name    : IntrinsicCutCost.theorem_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:12.99642+00:00
-- url     : https://prove2.me/theorems/d4362435-c26e-50dd-b7cb-797d0f2239d9
-- title:
--   Theorem 3.8: exact interaction cost of a cut
-- statement:
--   In the bipartite model of Definition 3.7 (Alice holds $U$, Bob holds $U^c$; arbitrary local instruments with unlimited local ancillas and memory; free classical communication, randomness and processing; the data returned to their original registers), let $\chi=\chi_U(S)$ for a stabilizer code with independent commuting signed generators.
--
--   1. With $m$ shared Bell pairs and no crossing operation, exact extraction is possible if and only if $m\ge\chi$.
--   2. If the only crossing operations are CNOTs (product ancillas), every exact protocol uses at least $\chi$ of them on each nonzero branch, and some exact protocol uses exactly $\chi$.
--   3. With arbitrary crossing two-qubit instruments, every exact protocol uses at least $\lceil\chi/2\rceil$ on each nonzero branch, and some exact protocol attains this count using unitary gates.
--   4. If crossing operations are restricted to given links between local ancillas whose maximum matching has size $\nu\ge1$ (each party moving states freely between link qubits and storage), the minimum number of layers containing crossing operations is $\lceil\chi/\nu\rceil$ for CNOTs and $\lceil\chi/(2\nu)\rceil$ for arbitrary two-qubit instruments.
--
--   So under free local processing the intrinsic cut cost is exactly the Bell-pair cost and the crossing-CNOT cost, and twice the crossing cost of arbitrary two-qubit operations.
--
--   Differences from the source:
--   - reading: the minimum number of layers containing crossing operations is ⌈χ/ν⌉ (resp. ⌈χ/(2ν)⌉) → every exact protocol has at least that many crossing layers on each nonzero branch, and some exact protocol has at most that many on every nonzero branch; reason: this is what a minimum over protocols of the worst-case count means
--   - reading: some protocol uses exactly χ (resp. attains ⌈χ/2⌉) → some exact protocol has exactly χ (resp. ⌈χ/2⌉) crossing operations on every nonzero branch; reason: the attaining protocols of Appendix B use a fixed number of crossing gates
--   - encoding: crossing links between link qubits → links given as pairs (Alice ancilla index, Bob ancilla index); a protocol must place its link qubits at these indices; reason: the protocol chooses its storage freely; only the link pattern is fixed
--   - encoding: product ancillas initially (all non-Bell work registers) → every ancilla that does not hold a Bell-pair half starts in |0⟩; reason: preparing any product state from |0⟩ is a free local instrument; it adds no crossing operation and no crossing layer, so every count is unchanged
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Theorem 3.8, pp. 17-18; Appendix B.1-B.2, pp. 41-43

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_cf.hex_ce.Def_IntrinsicCutCost_Network

namespace IntrinsicCutCost

open Matrix

/-- Theorem 3.8 (arXiv:2609.39705v2, pp. 17-18): exact interaction cost of a cut in the bipartite
model of Definition 3.7 (Alice holds `U`, Bob holds `Uᶜ`; free local instruments, unlimited local
ancillas, free classical communication), with `χ = χ_U(S)`:
1. with `m` shared Bell pairs and no crossing operation, exact extraction is possible iff
   `m ≥ χ`;
2. with CNOTs as the only crossing operations (product ancillas), every exact protocol uses at
   least `χ` on each nonzero branch, and some protocol uses exactly `χ`;
3. with arbitrary crossing two-qubit instruments, every exact protocol uses at least `⌈χ/2⌉` on
   each nonzero branch, and some protocol attains this with unitary gates;
4. if crossing operations are restricted to links of maximum matching size `ν ≥ 1`, the minimum
   number of layers containing crossing operations is `⌈χ/ν⌉` for CNOTs and `⌈χ/(2ν)⌉` for
   arbitrary two-qubit instruments. -/
theorem theorem_3_8 {D : Type} [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    (∀ m : ℕ, (∃ π : NetProtocol (bipOwn U) (some ∅) (Fin C.r → ZMod 2),
        π.nBell = m ∧ π.IsExact C) ↔ chi C.space (U : Set D) ≤ m) ∧
    ((∀ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 →
        π.AllCross QOp.IsCNOT → π.IsExact C →
        ∀ β, π.K β ≠ 0 → chi C.space (U : Set D) ≤ π.crossCount β) ∧
      ∃ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 ∧
        π.AllCross QOp.IsCNOT ∧ π.IsExact C ∧
        ∀ β, π.K β ≠ 0 → π.crossCount β = chi C.space (U : Set D)) ∧
    ((∀ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 → π.IsExact C →
        ∀ β, π.K β ≠ 0 → ⌈(chi C.space (U : Set D) : ℝ) / 2⌉₊ ≤ π.crossCount β) ∧
      ∃ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 ∧
        π.AllCross QOp.IsUnitary ∧ π.IsExact C ∧
        ∀ β, π.K β ≠ 0 → π.crossCount β = ⌈(chi C.space (U : Set D) : ℝ) / 2⌉₊) ∧
    ∀ Lk : Finset (ℕ × ℕ), 1 ≤ linkMatching Lk →
      ((∀ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 →
          π.AllCross QOp.IsCNOT → π.IsExact C →
          ∀ β, π.K β ≠ 0 →
            ⌈(chi C.space (U : Set D) : ℝ) / linkMatching Lk⌉₊ ≤ π.crossLayers β) ∧
        ∃ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 ∧
          π.AllCross QOp.IsCNOT ∧ π.IsExact C ∧
          ∀ β, π.K β ≠ 0 →
            π.crossLayers β ≤ ⌈(chi C.space (U : Set D) : ℝ) / linkMatching Lk⌉₊) ∧
      ((∀ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 →
          π.IsExact C → ∀ β, π.K β ≠ 0 →
            ⌈(chi C.space (U : Set D) : ℝ) / (2 * linkMatching Lk)⌉₊ ≤ π.crossLayers β) ∧
        ∃ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 ∧
          π.IsExact C ∧ ∀ β, π.K β ≠ 0 →
            π.crossLayers β ≤ ⌈(chi C.space (U : Set D) : ℝ) / (2 * linkMatching Lk)⌉₊) := by sorry

end IntrinsicCutCost
