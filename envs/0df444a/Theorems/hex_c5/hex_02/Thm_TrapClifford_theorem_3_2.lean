-- Prove2me | Theorems.hex_c5.hex_02.Thm_TrapClifford_theorem_3_2
-- name    : TrapClifford.theorem_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:31.928587+00:00
-- url     : https://prove2.me/theorems/c502be0e-21a9-52dd-a17c-11b0f1ba2f2a
-- title:
--   Theorem 3.2 — trapdoored Clifford distributions over $\bar{\mathcal C}_n$: $\tilde O(n^{1+\delta})$ / $\tilde O(n)$, pseudorandom operator marginal
-- statement:
--   1. Under the standard (dual) ring-LPN assumption, for any fixed $0<\delta<1$, there is an $\tilde O(n^{1+\delta})$-samplable trapdoored Clifford distribution over $\bar{\mathcal C}_n$ supporting $\tilde O(n^{1+\delta})$-efficient quantum application $\mathrm{app}$ and classical evaluation of $\mathrm{tab}$.
--   2. Under the strong (dual) ring-LPN assumption, there is an $\tilde O(n)$-samplable trapdoored Clifford distribution over $\bar{\mathcal C}_n$ supporting $\tilde O(n)$-efficient quantum application $\mathrm{app}$ and classical evaluation of $\mathrm{tab}$.
--
--   In each case, the operator marginal (its signed tableau) is computationally indistinguishable from $\mathrm{Unif}(\bar{\mathcal C}_n)$, the uniform distribution on the $n$-qubit Clifford group modulo phase.
--
--   Concretely, every sample comes with a circuit of $\tilde O(n^{1+\delta})$ (resp. $\tilde O(n)$) basic Clifford gates and ancillas that applies the sampled Clifford $C$ to any state, returning the ancillas to $|0\rangle$, and with a linear circuit of the same size for its action on Pauli labels. No QPT algorithm given the full signed tableau can tell these samples apart from uniform Cliffords.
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
--   - encoding: the operator marginal over C̄_n vs Unif(C̄_n) → the signed tableau of the implemented Clifford (bits) vs the uniform law on the set of signed tableaux of Clifford unitaries; reason: Remark 2.3 (the distinguisher receives the signed tableau); a Clifford modulo phase is determined by its signed tableau
--   - reading: classical evaluation of tab (the conjugation action on Pauli labels) → a linear circuit over F₂ computing p ↦ Sp for the tableau matrix S; reason: conjugation maps X^{p₁}Z^{p₂} to X^{p₁'}Z^{p₂'} up to phase with (p₁', p₂') = S(p₁, p₂) (p. 18)
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 20, Theorem 3.2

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

/-- **Theorem 3.2 (Trapdoored Clifford distributions)** (Hhan–Lee, arXiv:2610.01848v1, p. 20).
(i) Under the standard (dual) ring-LPN assumption, for any fixed `0 < δ < 1`, there is an
`Õ(n^{1+δ})`-samplable trapdoored Clifford distribution over `C̄_n` supporting
`Õ(n^{1+δ})`-efficient quantum application `app` and classical evaluation of `tab`. (ii) Under the
strong (dual) ring-LPN assumption, there is an `Õ(n)`-samplable trapdoored Clifford distribution
over `C̄_n` supporting `Õ(n)`-efficient quantum application `app` and classical evaluation of
`tab`. In each case the operator marginal (its signed tableau) is computationally
indistinguishable from `Unif(C̄_n)`. -/
theorem theorem_3_2 :
    (StdLPN (ZMod 2) → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ S : Machine, IsTrapCliffDist false S ∧
        CliffTildeBounds false S (fun n => (n : ℝ) ^ (1 + δ))) ∧
    (StrongLPN (ZMod 2) →
      ∃ S : Machine, IsTrapCliffDist false S ∧ CliffTildeBounds false S (fun n => (n : ℝ))) := by sorry

end TrapClifford
