-- Prove2me | Theorems.hex_97.hex_08.Thm_TrapClifford_depth_log_cubed
-- name    : TrapClifford.depth_log_cubed
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:32.159723+00:00
-- url     : https://prove2.me/theorems/9708c648-ef15-5293-9943-4cd98827365a
-- title:
--   Section 3.3 (unnumbered) — $\mathrm{app}$ and $\mathrm{app}^{-1}$ in depth $O(\log^3 n)$ with the same gate and ancilla bounds
-- statement:
--   Using the modified matrix samplers of Section 2.6, the constructions of Theorems 3.1 and 3.2 support quantum application and its inverse in depth $O(\log^3n)$, with the same gate-count and ancilla bounds. Connectivity is all-to-all: any qubit permutation is two layers of disjoint SWAP gates.
--
--   Formally, under the standard assumption (every fixed $0<\delta<1$, bound $\tilde O(n^{1+\delta})$) and under the strong assumption (bound $\tilde O(n)$), there are:
--
--   - for $H=\bar{\mathcal F}_n$ and $H=\bar{\mathcal B}_n$, a trapdoored distribution with all guarantees of Theorem 3.1 and of the inverse actions $\mathrm{app}^{-1}$, $\mathrm{tab}^{-1}$;
--   - a trapdoored Clifford distribution with all guarantees of Theorem 3.2 and an $\mathrm{app}^{-1}$ circuit at the same gate and ancilla bound.
--
--   In every case, with overwhelming probability, the circuits for $\mathrm{app}$ and $\mathrm{app}^{-1}$ have depth at most $C\log_2^3(n+2)$.
--
--   Differences from the source:
--   - reading: the standard / strong (dual) ring-LPN assumption in Section 3 → StdLPN / StrongLPN over F₂; reason: Section 3: 'Throughout this section, the underlying field is F₂'
--   - reading: the standard (dual) ring-LPN assumption (Conjecture 2.4, 'for a suitable noise rate') → StdLPN: Conjecture 2.4 for every noise rate with 0 < ε(n) < 1/4 for all n and nε(n)/log² n → ∞; reason: the proofs (Lemma 2.8) apply the conjecture to every rate in this range
--   - reading: the strong (dual) ring-LPN assumption (Conjecture 2.5) → StrongLPN: some α ∈ (0,1) such that every quantum algorithm run within ⌊2^{(nε(n))^α}⌋ steps has advantage ≤ 2^{−(nε(n))^α} for large n, for every admissible rate; reason: Conjecture 2.5 as printed; a time-T distinguisher is a QAlg with budget T
--   - reading: sampling time / running time of an algorithm (word RAM with Θ(log n)-bit words, footnote 2) → the number of steps of a word-RAM machine (`Machine`, word size κ(⌊log₂ n⌋+1) bits, uniformly random words) on input [n, m(n)] (samplers) or the encoded input; reason: footnote 2 fixes the model; one program for all n is the uniform reading of 'efficiently samplable'
--   - encoding: Õ(f) = O(f · polylog n) → C · f(n) · log₂(n+2)^K for constants C, K; reason: Section 1.3 definition of Õ; the shift by 2 changes finitely many n and keeps the factor ≥ 1
--   - encoding: with overwhelming probability → with probability ≥ 1 − μ(n) for a negligible μ (PPADSIS.SubexpSIS.Negligible); reason: footnote 1, p. 6
--   - reading: QPT distinguisher → a quantum algorithm (QAlg: a word-RAM computation outputs a circuit over X, H, P, T, CX, run on |0…0⟩ and fully measured, then word-RAM post-processing) whose total step count plus gate count is at most (n+2)^k; reason: the standard uniform model of quantum polynomial time with a finite universal gate set; the paper fixes none
--   - reading: Q_app,F uses O(T) basic Clifford gates X, H, P, CX and r = O(T) ancillary qubits, Q_app,F(|ψ⟩|0⟩^{⊗r}) = F|ψ⟩|0⟩^{⊗r} → a circuit over {X, H, P, CX} with at most T gates and at most T ancilla qubits that implements F with clean ancillas up to one global phase, for every |ψ⟩; reason: operators are taken modulo global phase (P̄_n, C̄_n, p. 17)
--   - reading: C_{f,M} 'can be evaluated in time T on every input' → C_{f,M} is a linear arithmetic circuit over F_q (gates x+y and c·x) with at most T gates; reason: Remark 2.12: every trapdoor circuit of the paper is linear; the proofs bound circuit size, and a size-s linear circuit is evaluated in O(s) steps
--   - encoding: trapdoor tuple (F, Q_app,F, C_tab,F) → sampler output: encoded quantum circuits, then linear circuits over F₂, then auxiliary words; the operator is the one implemented by Q_app; reason: Remark 2.3; the paper fixes no encoding
--   - encoding: depth O(log³ n) → C · log₂(n+2)³ w.o.p., depth = number of layers of gates on disjoint qubits; reason: all-to-all connectivity of Section 3.2
--   - encoding: the operator marginal over C̄_n vs Unif(C̄_n) → the signed tableau of the implemented Clifford vs the uniform law on signed tableaux of Clifford unitaries; reason: Remark 2.3
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 21, Section 3.3 (last paragraph)

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_de.hex_3b.Def_TrapClifford_Clifford_Basic
import Definitions.hex_11.hex_42.Def_TrapClifford_Clifford_Trapdoored

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-- **Section 3.3, polylogarithmic-depth Clifford implementation** (unnumbered; Hhan–Lee,
arXiv:2610.01848v1, p. 21). Using the modified matrix samplers, the constructions of Theorems 3.1
and 3.2 support quantum application and its inverse in depth `O(log³ n)`, with the same
gate-count and ancilla bounds (all-to-all connectivity). Formally, under each assumption: for
`H = F̄_n`, `B̄_n` a trapdoored distribution as in Theorem 3.1 with `app⁻¹`, `tab⁻¹` (Section 3.2),
and a trapdoored Clifford distribution as in Theorem 3.2 with `app⁻¹` at the same bound, whose
circuits for `app` and `app⁻¹` have depth `O(log³ n)` with overwhelming probability. -/
theorem depth_log_cubed :
    (StdLPN (ZMod 2) → ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∀ borel : Bool, ∃ S : Machine, IsTrapHFDist borel true S ∧
        CliffTildeBounds true S (fun n => (n : ℝ) ^ (1 + δ)) ∧
        ∃ C : ℕ, QDepthIn S 0 (fun n => C * polylog 3 n) ∧ QDepthIn S 1 (fun n => C * polylog 3 n)) ∧
      (∃ S : Machine, IsTrapCliffDist true S ∧
        CliffTildeBounds false S (fun n => (n : ℝ) ^ (1 + δ)) ∧
        ∃ C K : ℕ, QAppEfficientIn S 1 (fun n => C * (n : ℝ) ^ (1 + δ) * polylog K n) ∧
          QDepthIn S 0 (fun n => C * polylog 3 n) ∧ QDepthIn S 1 (fun n => C * polylog 3 n))) ∧
    (StrongLPN (ZMod 2) →
      (∀ borel : Bool, ∃ S : Machine, IsTrapHFDist borel true S ∧
        CliffTildeBounds true S (fun n => (n : ℝ)) ∧
        ∃ C : ℕ, QDepthIn S 0 (fun n => C * polylog 3 n) ∧ QDepthIn S 1 (fun n => C * polylog 3 n)) ∧
      (∃ S : Machine, IsTrapCliffDist true S ∧ CliffTildeBounds false S (fun n => (n : ℝ)) ∧
        ∃ C K : ℕ, QAppEfficientIn S 1 (fun n => C * (n : ℝ) * polylog K n) ∧
          QDepthIn S 0 (fun n => C * polylog 3 n) ∧ QDepthIn S 1 (fun n => C * polylog 3 n))) := by sorry

end TrapClifford
