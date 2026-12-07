-- Prove2me | Theorems.hex_ce.hex_dc.Thm_TrapClifford_corollary_2_13
-- name    : TrapClifford.corollary_2_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:48.802885+00:00
-- url     : https://prove2.me/theorems/cedc57b9-9cec-5e74-a19c-66b8f3ecd968
-- title:
--   Corollary 2.13 — trapdoored $U^\circ_n, L^\circ_n, U_n, L_n, \mathrm{Sym}_n$ with $\mathrm{mult}$ and $\mathrm{multT}$
-- statement:
--   Let $H$ be any of the families $U^\circ_n$, $L^\circ_n$, $U_n$, $L_n$, $\mathrm{Sym}_n$.
--
--   1. Under the standard (dual) ring-LPN assumption, for any fixed $0<\delta<1$, there is an $\tilde O(n^{1+\delta})$-samplable trapdoored matrix distribution over $H$ supporting $\tilde O(n^{1+\delta})$-efficient evaluation of both $\mathrm{mult}$ and $\mathrm{multT}$.
--   2. Under the strong (dual) ring-LPN assumption, there is an $\tilde O(n)$-samplable trapdoored matrix distribution over $H$ supporting $\tilde O(n)$-efficient evaluation of both $\mathrm{mult}$ and $\mathrm{multT}$.
--
--   The symmetric case supplies the quadratic-form parameter $\Gamma$ of the Hadamard-free Cliffords in Section 3.
--
--   Differences from the source:
--   - reading: the standard (dual) ring-LPN assumption (Conjecture 2.4, 'for a suitable noise rate') → StdLPN: Conjecture 2.4 for every noise rate with 0 < ε(n) < 1/4 for all n and nε(n)/log² n → ∞; reason: the proofs (Lemma 2.8) apply the conjecture to every rate in this range
--   - reading: the strong (dual) ring-LPN assumption (Conjecture 2.5) → StrongLPN: some α ∈ (0,1) such that every quantum algorithm run within ⌊2^{(nε(n))^α}⌋ steps has advantage ≤ 2^{−(nε(n))^α} for large n, for every admissible rate; reason: Conjecture 2.5 as printed; a time-T distinguisher is a QAlg with budget T
--   - reading: sampling time / running time of an algorithm (word RAM with Θ(log n)-bit words, footnote 2) → the number of steps of a word-RAM machine (`Machine`, word size κ(⌊log₂ n⌋+1) bits, uniformly random words) on input [n, m(n)] (samplers) or the encoded input; reason: footnote 2 fixes the model; one program for all n is the uniform reading of 'efficiently samplable'
--   - reading: C_{f,M} 'can be evaluated in time T on every input' → C_{f,M} is a linear arithmetic circuit over F_q (gates x+y and c·x) with at most T gates; reason: Remark 2.12: every trapdoor circuit of the paper is linear; the proofs bound circuit size, and a size-s linear circuit is evaluated in O(s) steps
--   - encoding: Õ(f) = O(f · polylog n) → C · f(n) · log₂(n+2)^K for constants C, K; reason: Section 1.3 definition of Õ; the shift by 2 changes finitely many n and keeps the factor ≥ 1
--   - encoding: with overwhelming probability → with probability ≥ 1 − μ(n) for a negligible μ (PPADSIS.SubexpSIS.Negligible); reason: footnote 1, p. 6
--   - reading: QPT distinguisher → a quantum algorithm (QAlg: a word-RAM computation outputs a circuit over X, H, P, T, CX, run on |0…0⟩ and fully measured, then word-RAM post-processing) whose total step count plus gate count is at most (n+2)^k; reason: the standard uniform model of quantum polynomial time with a finite universal gate set; the paper fixes none
--   - encoding: the distinguisher receives the explicit matrix M → the input word list [n] followed by the entries of M row by row, each field element coded through the fixed bijection F_q ≃ Fin q; reason: Remark 2.3; the paper fixes no encoding
--   - encoding: a sampled tuple (M, {C_{f_i,M}}) → the sampler output: the encoded linear circuits C_mult, C_{f_1}, … followed by auxiliary words; M is the matrix computed by C_mult; reason: Remark 2.3: the trapdoor is the succinct description of M and the distinguisher gets the explicit M; every distribution of the paper supports mult
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 11, Corollary 2.13

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_ad.hex_fe.Def_TrapClifford_Matrix_Trapdoored
import Definitions.hex_20.hex_33.Def_TrapClifford_Matrix_Constructions

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-- **Corollary 2.13** (Hhan–Lee, arXiv:2610.01848v1, p. 11). For each of the families
`U°_n, L°_n, U_n, L_n, Sym_n`: (i) under the standard (dual) ring-LPN assumption, for any fixed
`0 < δ < 1`, an `Õ(n^{1+δ})`-samplable trapdoored matrix distribution over the family supporting
`Õ(n^{1+δ})`-efficient `mult` and `multT`; (ii) under the strong assumption, the same with
`Õ(n)`. -/
theorem corollary_2_13 (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∀ H ∈ [strictUpper F, strictLower F, upperTri F, lowerTri F, symMat F],
      (StdLPN F → ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ S : Machine, TrapMatGuarantee H [MatMap.multT] (fun n => (n : ℝ) ^ (1 + δ)) S) ∧
      (StrongLPN F → ∃ S : Machine, TrapMatGuarantee H [MatMap.multT] (fun n => (n : ℝ)) S) := by sorry

end TrapClifford
