-- Prove2me | Theorems.hex_81.hex_7a.Thm_QAdviceGoodCodes_theorem_5_22
-- name    : QAdviceGoodCodes.theorem_5_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:03:49.584876+00:00
-- url     : https://prove2.me/theorems/817afcd3-2090-5a04-957f-a396b914219f
-- title:
--   Theorem 5.22 (p. 18): the biased Yamakawa-Zhandry algorithm: running time, advice size and success probability
-- statement:
--   There is an absolute constant $c$ such that the following holds. Let $\mathbb F_q$ be a finite field of characteristic $r$ (elements written in binary through coordinates in an $\mathbb F_r$-basis), $s\ge1$, $C\subseteq\Sigma^n=(\mathbb F_q^s)^n$ an $\mathbb F_q$-linear code, $\mathrm{Dec}_{C^\perp}:\Sigma^n\to\Sigma^n$, $S\subseteq\{0,1\}^n$, $p\in[0,1/2]$ and $\mu:\mathbb N\to[0,1]$ such that $(C,\mathrm{Dec}_{C^\perp})$ is $(p,\mu,S)$-good. Let $\mathsf{BiasedYZ}$ be the algorithm of Figure 1 and $|\mathsf{adv}_H\rangle$ the state of Definition 5.21. Then for all $\lambda\in\mathbb N$:
--   1. $\mathsf{BiasedYZ}$ runs in time $\mathrm{poly}(n,s,\log q,\lambda)+T_{\mathrm{Dec}}$: some circuit with at most $c(n+s+\lceil\log_2q\rceil+\lambda+1)^c$ gates from $\{H,S,T,X,\mathrm{CNOT}\}$ and one decoder gate $|a\rangle|u\rangle\mapsto|a\rangle|u-\mathrm{Dec}_{C^\perp}(a)\rangle$ (cost $T_{\mathrm{Dec}}$) implements Figure 1 with precision $2^{-4\lambda}$ (on every honest advice state and input, its output distribution is within total variation $2^{-4\lambda}$ of exact Figure 1);
--   2. for all $C$ and $H$, $|\mathsf{adv}_H\rangle$ is a state on at most $c(sn\lceil\log_2q\rceil+1)=O(sn\log q)$ qubits;
--   3. for every circuit implementing Figure 1 with precision $2^{-4\lambda}$ and every $b\in S$,
--   $$\Pr_{H\leftarrow\mathrm{Bias}_{n,p,\Sigma}}\Big[\Pr\big[(b,v)\in R_{C,H}:v\leftarrow\mathsf{BiasedYZ}(|\mathsf{adv}_H\rangle,b)\big]\ge1-16\mu(\lambda)^{1/4}-2^{-4\lambda}\Big]\ge1-\big(2n(1-p)^{|\Sigma|}+2\mu(\lambda)^{1/2}\big).$$
--
--   Differences from the source:
--   - reading: BiasedYZ = "the quantum algorithm described in Figure 1", whose QFTs are approximated (proof: total error 2^{−4λ}/4 in operator norm) → a circuit over H, S, T, X, CNOT plus a decoder gate whose output distribution on every honest advice state |adv_H⟩ ≠ |⊥⟩ and every input b is within total variation 2^{−4λ} of exact Figure 1; item 1 asserts such a circuit with the gate bound, item 3 holds for every such circuit; reason: the 2^{−4λ} term of item 3 is this approximation error (operator-norm error 2^{−4λ}/4 gives total variation ≤ 2^{−4λ} by Lemma 5.9); inputs |⊥⟩ are failures in item 3, so the circuit's behaviour on them is unconstrained
--   - reading: runs in time poly(n, s, log q, λ) + T_Dec, T_Dec the time to compute Dec_{C^⊥} → ∃ absolute c (before all parameters): at most c(n + s + ⌈log₂ q⌉ + λ + 1)^c elementary gates and at most one decoder gate |a⟩|u⟩ ↦ |a⟩|u − Dec(a)⟩; reason: the proof counts step 4 (one application of U_Dec) as T_Dec and everything else as poly(n, s, log q, λ); one fixed polynomial is the existential reading of poly(·)
--   - encoding: |adv_H⟩ is an O(sn log q)-qubit state → at most c(s·n·⌈log₂ q⌉ + 1) qubits, the same constant c; reason: the +1 matters only at n = 0, where sn log q = 0 but |⊥⟩ needs its flag qubit
--   - generalization: field elements of 𝔽_q in an unspecified binary representation → every representation through coordinates in an 𝔽_r-basis (an additive isomorphism 𝔽_q ≅ 𝔽_r^m), size(r) bits per coordinate; reason: the running-time claim needs an efficient representation; each 𝔽_r-basis gives one (addition coordinatewise, QFT_q a QFT over 𝔽_r^m composed with a linear map) and the statement holds for all of them
--   - encoding: H : [n] × Σ → {0,1} → curried H : [n] → (Σ → {0,1}); reason: Lean convention; same functions
-- source:
--   arXiv:2602.09385v2, Theorem 5.22, p. 18

import Mathlib
import Definitions.hex_81.hex_50.Def_QAdviceGoodCodes_YZCircuit

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Theorem 5.22** (arXiv:2602.09385v2, p. 18). Fix an `F_q`-linear code `C ⊆ Σ^n = (F_q^s)^n`,
a function `Dec_{C^⊥} : Σ^n → Σ^n`, a set `S ⊆ {0,1}^n`, `p ∈ [0, 1/2]` and `μ : ℕ → [0, 1]` such
that `(C, Dec_{C^⊥})` is `(p, μ, S)`-good. Let `BiasedYZ` be the algorithm of Figure 1 and
`|adv_H⟩` the state of Definition 5.21. Then for all `λ ∈ ℕ`:
1. `BiasedYZ` runs in time `poly(n, s, log q, λ) + T_Dec`: it is implemented, with total-variation
   precision `2^{−4λ}`, by a circuit with at most `c(n + s + ⌈log₂ q⌉ + λ + 1)^c` gates from
   `{H, S, T, X, CNOT}` and one decoder gate, for an absolute constant `c`;
2. for all `C` and `H`, `|adv_H⟩` is an `O(sn log q)`-qubit state;
3. for all `b ∈ S`, with probability at least `1 − (2n(1 − p)^{|Σ|} + 2μ(λ)^{1/2})` over
   `H ← Bias_{n,p,Σ}`, `BiasedYZ(|adv_H⟩, b)` outputs `v` with `(b, v) ∈ R_{C,H}` with probability
   at least `1 − 16μ(λ)^{1/4} − 2^{−4λ}`. -/
theorem theorem_5_22 :
    ∃ c : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ)
      (e : F ≃+ (Fin m → ZMod (ringChar F))) (s n : ℕ), 1 ≤ s →
      ∀ (C : Submodule F (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F)
        (S : Set (Fin n → Bool)) (p : ℝ), 0 ≤ p → p ≤ 1 / 2 → ∀ μ : ℕ → ℝ,
      (∀ lam, 0 ≤ μ lam ∧ μ lam ≤ 1) → IsGood (C : Set (Word (Fin n) s F)) Dec p μ S →
      ∀ lam : ℕ,
        (∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (Circ : YZCircuit F Q n s m),
          Implements e Dec (C : Set (Word (Fin n) s F)) Circ (((2 : ℝ) ^ (4 * lam))⁻¹) ∧
          Circ.elemCount ≤ c * (n + s + Nat.clog 2 (Fintype.card F) + lam + 1) ^ c ∧
          Circ.decCount ≤ 1) ∧
        Fintype.card (AdvBit n s m (Nat.size (ringChar F))) ≤
          c * (s * n * Nat.clog 2 (Fintype.card F) + 1) ∧
        ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Circ : YZCircuit F Q n s m),
          Implements e Dec (C : Set (Word (Fin n) s F)) Circ (((2 : ℝ) ^ (4 * lam))⁻¹) →
          ∀ b ∈ S,
            1 - (2 * n * (1 - p) ^ Fintype.card (Fin s → F) + 2 * μ lam ^ ((1 : ℝ) / 2)) ≤
              biasPr p (fun H : Fin n → (Fin s → F) → Bool =>
                1 - 16 * μ lam ^ ((1 : ℝ) / 4) - ((2 : ℝ) ^ (4 * lam))⁻¹ ≤
                  Circ.outPr e Dec (C : Set (Word (Fin n) s F)) H b
                    {v | (b, v) ∈ codeRel (C : Set (Word (Fin n) s F)) H}) := by sorry

end QAdviceGoodCodes
