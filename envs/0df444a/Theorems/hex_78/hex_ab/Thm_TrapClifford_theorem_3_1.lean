-- Prove2me | Theorems.hex_78.hex_ab.Thm_TrapClifford_theorem_3_1
-- name    : TrapClifford.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:25.156798+00:00
-- url     : https://prove2.me/theorems/78ab0593-30ac-545a-a0b2-cacd38da079f
-- title:
--   Theorem 3.1 — trapdoored Hadamard-free ($\bar{\mathcal F}_n$) and Borel ($\bar{\mathcal B}_n$) Cliffords with $\mathrm{app}$ and $\mathrm{tab}$
-- statement:
--   Let $H$ be $\bar{\mathcal F}_n$ or $\bar{\mathcal B}_n$.
--
--   1. Under the standard (dual) ring-LPN assumption, for any fixed $0<\delta<1$, there is an $\tilde O(n^{1+\delta})$-samplable trapdoored distribution over $H$ supporting $\tilde O(n^{1+\delta})$-efficient quantum application $\mathrm{app}$ and classical evaluation of $\mathrm{tab}$.
--   2. Under the strong (dual) ring-LPN assumption, the same holds with $\tilde O(n)$.
--
--   In each case, the distribution of $F$, represented by $F(a,b,\Gamma,\Delta)$, is computationally indistinguishable from $\mathrm{Unif}(H)$.
--
--   Here $\mathrm{app}(F,|\psi\rangle)=F|\psi\rangle$ is realized by a circuit of basic Clifford gates with clean ancillas, and $\mathrm{tab}(F,[p_1,p_2]^T)=[\Delta p_1,\Delta^{-T}(\Gamma p_1+p_2)]^T$ is realized by a linear circuit over $\mathbb F_2$. The Borel case supplies the two outer factors of the Bruhat decomposition used for Theorem 3.2.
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
--   - encoding: the distribution of F, represented by F(a, b, Γ, Δ), vs Unif(H) → the parameters (a, b, Γ, Δ) of the implemented operator (bits) vs uniform parameters in F₂^n × F₂^n × Sym_n × GL(n, F₂) (resp. × L*_n); reason: the parametrization is injective modulo phase, and the paper identifies Unif(H) with uniform parameters (proof of Theorem 3.1)
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 19, Theorem 3.1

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

/-- **Theorem 3.1 (Trapdoored Hadamard-free Clifford operators)** (Hhan–Lee,
arXiv:2610.01848v1, p. 19). Let `H` be `F̄_n` or `B̄_n`. (i) Under the standard (dual) ring-LPN
assumption (over `F₂`), for any fixed `0 < δ < 1`, there is an `Õ(n^{1+δ})`-samplable trapdoored
distribution over `H` supporting `Õ(n^{1+δ})`-efficient quantum application `app` and classical
evaluation of `tab`. (ii) Under the strong (dual) ring-LPN assumption, the same with `Õ(n)`. In
each case the distribution of `F`, represented by `F(a, b, Γ, Δ)`, is computationally
indistinguishable from `Unif(H)`. -/
theorem theorem_3_1 :
    (StdLPN (ZMod 2) → ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ borel : Bool,
      ∃ S : Machine, IsTrapHFDist borel false S ∧
        CliffTildeBounds false S (fun n => (n : ℝ) ^ (1 + δ))) ∧
    (StrongLPN (ZMod 2) → ∀ borel : Bool,
      ∃ S : Machine, IsTrapHFDist borel false S ∧ CliffTildeBounds false S (fun n => (n : ℝ))) := by sorry

end TrapClifford
