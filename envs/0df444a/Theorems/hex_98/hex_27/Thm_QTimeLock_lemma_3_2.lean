-- Prove2me | Theorems.hex_98.hex_27.Thm_QTimeLock_lemma_3_2
-- name    : QTimeLock.lemma_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:50.071259+00:00
-- url     : https://prove2.me/theorems/98278c74-656b-5180-ab94-f34d8bbc85a8
-- title:
--   Lemma 3.2 — efficiency of Construction 3.1 (corrected: $T\ge1$)
-- statement:
--   Construction 3.1 is efficient in the sense of Definition 2.4. Time is counted as in the proof: every one- or two-qubit gate and every oracle call is one operation. There is one exponent $c$ such that, for every family of $[\lambda k,k,\lambda]$-code encoders used by the construction, every $\lambda$, every delay $T\ge1$ and every $s\in\{0,1\}$, the following hold.
--
--   1. $\mathrm{PGen}^H(1^\lambda,T,s)$ is computed exactly by an oracle circuit whose running time is at most
--   $$t_{\mathrm{gen}}(\lambda,\log T)=(\lambda+\lfloor\log_2T\rfloor+2)^c .$$
--   Exactly means that, for every oracle $H$, the circuit outputs the puzzle state once its ancillas are traced out.
--   2. $\mathrm{PSolve}^H(1^\lambda,T,\cdot)$ is computed exactly by an oracle circuit whose running time is at most
--   $$t_{\mathrm{sol}}(\lambda,T)=(\lambda+T+2)^c$$
--   and which uses at most $T$ query rounds. Exactly means that, for every oracle and every input state, the circuit's output distribution on $\{0,1,\bot\}$ equals the solver's.
--
--   Together with Lemmas 4.1 and 5.6, this makes Construction 3.1 a quantum time-lock puzzle: a solver needs $T$ query rounds, while generation takes time polynomial in $\lambda$ and $\log T$.
--
--   Differences from the source:
--   - reading: 'Theorem 3.1' is efficient → Construction 3.1 is efficient; reason: the paper prints every environment as 'Theorem'; Theorem 3.1 is Construction 3.1
--   - correction: Definition 2.4 for all λ and all T → only delays T ≥ 1; reason: at T = 0 the construction is undefined (k = −2), and any solver whose output depends on F needs at least one query round > T = 0 (counterexample T = 0); T = ω(1) (Section 2.2) excludes T = 0 for all but finitely many λ
--   - reading: running time of a quantum algorithm, 'allowing single-qubit rotations with efficiently computable angles' → number of exact one- and two-qubit gates plus oracle calls of an exact circuit implementation; uniform generation of the circuit is not modelled; reason: the proof of Lemma 3.2 fixes this operation count as the cost model; footnote 6 (finite gate set) is outside the plan
--   - reading: PSolve runs within the bounds on every generated puzzle → one fixed circuit that reproduces PSolve's output distribution on every input state; reason: the solver's operations do not depend on the input, so its circuit is the same on every puzzle
--   - encoding: polynomials t_gen(λ, log T), t_sol(λ, T) → (λ + ⌊log₂ T⌋ + 2)^c and (λ + T + 2)^c for one c; reason: every polynomial with nonnegative arguments is bounded by such a power and each such power is a polynomial
--   - generalization: the code C_{λ,k} with an efficient encoder (footnote 4: repetition code) → every family of linear encoders that are injective [λk, k, λ]-code encoders for λ ≥ 1, with the exponent c chosen before the family; reason: a linear encoder is computed by at most nk CNOT gates; specializes to the repetition code
--   - encoding: H_{i,λ}: {0,1}* → {0,1}^λ and F: {0,1}* → {0,1} → H_i on {0,1}^k × {0,1}^n and F on ({0,1}^k × {0,1}^n)^λ, uniform on the finite function space; reason: the construction only evaluates these inputs; answers elsewhere are independent uniform values an adversary can sample itself
--   - generalization: delays T = T(λ), polynomially bounded with T = ω(1) (Section 2.2) → every λ and every integer T ≥ 1, no growth or polynomial bound on T; reason: Definition 2.4's bounds are pointwise in (λ, T(λ)); the statement specializes to every source delay at every λ with T(λ) ≥ 1
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 12, Lemma 3.2 and its proof; p. 9, Definition 2.4

import Mathlib
import Definitions.hex_b7.hex_72.Def_QTimeLock_Construction

set_option autoImplicit false

namespace QTimeLock

/-- **Lemma 3.2 (Efficiency)** (arXiv:2609.38894v1, p. 12): Construction 3.1 is efficient
(Definition 2.4). Time is counted as in the proof: every one- or two-qubit gate and every oracle call
is one operation. There are polynomials `t_gen, t_sol` — here `(λ + L + 2)^c` for one exponent `c` —
such that for every code family of the construction, every `λ`, every delay `T ≥ 1` and every
`s ∈ {0,1}`:
1. `PGen^H(1^λ, T, s)` is computed exactly by a circuit of time at most `t_gen(λ, log T)`;
2. `PSolve^H(1^λ, T, ·)` is computed exactly by a circuit of time at most `t_sol(λ, T)` that uses at
   most `T` query rounds. -/
theorem lemma_3_2 :
    ∃ c : ℕ, ∀ (Enc : (lam k : ℕ) → (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2)),
      (∀ lam k, 1 ≤ lam → IsCodeEncoder (Enc lam k) lam) → ∀ lam T : ℕ, 1 ≤ T →
        (∀ s : ZMod 2, ∃ (a : ℕ)
            (C : Circuit (constrSpec lam (kOf T)) (PzWire lam (lam * kOf T) ⊕ Fin a)),
          C.WF ∧ ImplementsPGen (Enc lam (kOf T)) s C ∧ C.cost ≤ (lam + Nat.log 2 T + 2) ^ c) ∧
        (∃ (a : ℕ) (C : Circuit (constrSpec lam (kOf T)) (PzWire lam (lam * kOf T) ⊕ Fin a))
            (flag val : Fin a),
          C.WF ∧ ImplementsPSolve (Enc lam (kOf T)) T C flag val ∧ C.cost ≤ (lam + T + 2) ^ c ∧
            C.rounds ≤ T) := by sorry

end QTimeLock
