-- Prove2me | Theorems.hex_64.hex_2e.Thm_TrapClifford_lemma_2_6
-- name    : TrapClifford.lemma_2_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:50.77934+00:00
-- url     : https://prove2.me/theorems/642e4963-2c06-55e5-8703-1e2e13f2ff20
-- title:
--   Lemma 2.6 — base trapdoored matrices $\mathrm{DM}(n,m,\varepsilon)$: $O(nm\varepsilon)$ sampling and $\mathrm{mult}$
-- statement:
--   Let $m=m(n)=\Theta(n)$ and $\varepsilon(n)=(\log n)^c/n$ for a fixed constant $c>2$. Assume Conjecture 2.4 at the noise rate $\varepsilon(n)$: QPT distinguishers cannot tell $(Q,Qe)$ from $(Q,u)$, with $Q\leftarrow\mathrm{Unif}(\mathcal Q_n)$ and $e\leftarrow\mathrm{Ber}_{\mathbb F_q}(\varepsilon(n))^{2n}$. Then there are a sampler and a constant $C$ such that:
--
--   1. the sampler defines a trapdoored matrix distribution over $\mathrm{Mat}_{n\times m}(\mathbb F_q)$ supporting $\mathrm{mult}$;
--   2. it is $O(nm\varepsilon)$-samplable: with overwhelming probability it halts within $C\,n\,m(n)\,\varepsilon(n)$ steps;
--   3. it supports $O(nm\varepsilon)$-efficient $\mathrm{mult}$: with overwhelming probability the circuit $C_{\mathrm{mult}}$ has at most $C\,n\,m(n)\,\varepsilon(n)$ gates.
--
--   This is the base construction $\mathrm{DM}(n,m,\varepsilon)$ of [BCH+25], restated in the paper's efficiency terms. Every off-diagonal block of the triangular constructions is drawn from it.
--
--   Differences from the source:
--   - reading: m = Θ(n) → positive constants a, b with a n ≤ m(n) ≤ b n for all large n; the sampler receives m(n) as input; reason: a sampler cannot compute an arbitrary m(n)
--   - reading: Conjecture 2.4 at noise rate ε(n) → LPNHardAt for ε(n) = log₂(n)^c/n; reason: the lemma uses hardness at this single rate
--   - reading: sampling time / running time of an algorithm (word RAM with Θ(log n)-bit words, footnote 2) → the number of steps of a word-RAM machine (`Machine`, word size κ(⌊log₂ n⌋+1) bits, uniformly random words) on input [n, m(n)] (samplers) or the encoded input; reason: footnote 2 fixes the model; one program for all n is the uniform reading of 'efficiently samplable'
--   - reading: C_{f,M} 'can be evaluated in time T on every input' → C_{f,M} is a linear arithmetic circuit over F_q (gates x+y and c·x) with at most T gates; reason: Remark 2.12: every trapdoor circuit of the paper is linear; the proofs bound circuit size, and a size-s linear circuit is evaluated in O(s) steps
--   - encoding: with overwhelming probability → with probability ≥ 1 − μ(n) for a negligible μ (PPADSIS.SubexpSIS.Negligible); reason: footnote 1, p. 6
--   - reading: QPT distinguisher → a quantum algorithm (QAlg: a word-RAM computation outputs a circuit over X, H, P, T, CX, run on |0…0⟩ and fully measured, then word-RAM post-processing) whose total step count plus gate count is at most (n+2)^k; reason: the standard uniform model of quantum polynomial time with a finite universal gate set; the paper fixes none
--   - encoding: the distinguisher receives the explicit matrix M → the input word list [n] followed by the entries of M row by row, each field element coded through the fixed bijection F_q ≃ Fin q; reason: Remark 2.3; the paper fixes no encoding
--   - encoding: a sampled tuple (M, {C_{f_i,M}}) → the sampler output: the encoded linear circuits C_mult, C_{f_1}, … followed by auxiliary words; M is the matrix computed by C_mult; reason: Remark 2.3: the trapdoor is the succinct description of M and the distinguisher gets the explicit M; every distribution of the paper supports mult
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 8, Lemma 2.6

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

/-- **Lemma 2.6 ([BCH+25])** (Hhan–Lee, arXiv:2610.01848v1, p. 8). Let `m = Θ(n)` and
`ε(n) = (log n)^c / n` for a fixed constant `c > 2`. Under Conjecture 2.4 at noise rate `ε(n)`,
there is an `O(nmε)`-samplable trapdoored matrix distribution over `Mat_{n×m}(F_q)` supporting
`O(nmε)`-efficient evaluation of `mult`. -/
theorem lemma_2_6 (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : ℝ) (hc : 2 < c)
    (m : ℕ → ℕ)
    (hm : ∃ (a b : ℝ) (N : ℕ), 0 < a ∧ 0 < b ∧ ∀ n ≥ N, a * n ≤ m n ∧ (m n : ℝ) ≤ b * n)
    (hLPN : LPNHardAt F (fun n => Real.logb 2 n ^ c / n)) :
    ∃ (S : Machine) (C : ℕ),
      IsTrapMatDist (F := F) m (fun n => allMat F n (m n)) [] S ∧
      SamplableIn S m (fun n => C * ((n : ℝ) * m n * (Real.logb 2 n ^ c / n))) ∧
      EfficientIn (F := F) S m 0 (fun n => C * ((n : ℝ) * m n * (Real.logb 2 n ^ c / n))) := by sorry

end TrapClifford
