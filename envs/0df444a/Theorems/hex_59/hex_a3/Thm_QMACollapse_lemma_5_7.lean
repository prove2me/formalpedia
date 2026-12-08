-- Prove2me | Theorems.hex_59.hex_a3.Thm_QMACollapse_lemma_5_7
-- name    : QMACollapse.lemma_5_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:05.370495+00:00
-- url     : https://prove2.me/theorems/59a32fa4-da99-503f-a079-1aa95c5abb8f
-- title:
--   Lemma 5.7: communication compression of Definition 5.1 protocols from collapsing hashes: soundness loss O(ε) + negl, communication r·poly(λ, 1/ε), verifier time |x|·r·poly(λ, 1/ε)
-- statement:
--   Let $\Pi$ be an $r(\lambda)$-round interactive protocol satisfying Definition 5.1, with no private client input besides $s$, where $r$ is bounded by a fixed polynomial and the public input $x$ specifies the classical next-message and decision algorithms with description size $O(|x|)$. Assuming collapsing hash functions, for every $\varepsilon=1/\mathrm{poly}(\lambda)$ there is a compiled protocol $\tilde\Pi$ with negligible honest-completeness loss such that, for every QPT compiled prover $\tilde P^*$, there is a QPT original prover $P^*$ with
--   $$\Pr[\tilde V^{\tilde P^*}\text{ accepts}]\le\Pr[V^{P^*}\text{ accepts}]+O(\varepsilon)+\mathrm{negl}(\lambda).$$
--   Its communication is at most $r(\lambda)\mathrm{poly}(\lambda,1/\varepsilon)$ and its verifier time at most $|x|r(\lambda)\mathrm{poly}(\lambda,1/\varepsilon)$.
--
--   Differences from the source:
--   - reading: the public input x specifies the classical next-message and decision algorithms with description size O(|x|) → the client's classical messages and output are computed by one machine, uniformly in x, in time ≤ (m + 1)p(λ) on inputs of length m (which list x, the seed, the round and the transcript); reason: the classical algorithms are given by x and cost linear time in their input times poly(λ)
--   - reading: negligible honest-completeness loss → for every efficient honest prover of Π with copies of an m-qubit witness, a compiled honest prover with the same copies whose acceptance probability is at least the original's minus μ(λ), one μ for all instances of length ≤ q(λ), for every polynomial q; reason: completeness of Π̃ is relative to Π's honest prover
--   - reading: ε = 1/poly(λ), O(ε), poly(λ, 1/ε) → ε = 1/e(λ) for a polynomial e ≥ 1; O(ε) = C_ε · ε with an absolute constant C_ε chosen first; poly(λ, 1/ε) = C_q(λ + 1/ε + 2)^{k_q} with C_q, k_q depending only on the polynomial bounds p of Π (not on Π or ε); reason: the proof chooses accuracies so the errors sum to O(ε); the compiler's overhead depends only on Π's polynomial bounds
--   - reading: communication at most r(λ)poly(λ, 1/ε) → on instances of length ≤ q(λ) for every polynomial q and all λ ≥ λ₀(q); verifier time on every input; reason: instance sizes are polynomially bounded in λ (§2)
--   - reading: soundness error against QPT provers on input an arbitrary state → for every sequence of no-instances of polynomially bounded length and every non-uniform QPT prover with arbitrary initial state, acceptance ≤ s + μ(λ), μ depending on the prover; reason: negligible terms may depend on the adversary (§2)
--   - encoding: QPT parties, measurements, classical computation and messages → circuits over {H, CNOT, T} in the Watrous interaction model with deferred measurement; classical messages are messages the receiver decoheres; communication = 2 · rounds · message-register size; reason: standard equivalent model of quantum interactive protocols; polynomial overhead only
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Lemma 5.7, pp. 22–23

import Mathlib
import Definitions.hex_d7.hex_d2.Def_QMACollapse_Crypto
import Definitions.hex_27.hex_4b.Def_QMACollapse_BlindDelegation

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Lemma 5.7** (pp. 22–23; [BLM26, Theorem 18] extended). Let `Π` be an `r(λ)`-round protocol
satisfying Definition 5.1, with no private client input besides `s`, `r` bounded by a fixed
polynomial, and whose classical next-message and decision algorithms are specified by the public
input `x` (description size `O(|x|)`). Assuming collapsing hash functions, for every
`ε = 1/poly(λ)` there is a compiled protocol `Π̃` with negligible honest-completeness loss such
that for every QPT compiled prover `P̃*` there is a QPT original prover `P*` with
`Pr[Ṽ^{P̃*} accepts] ≤ Pr[V^{P*} accepts] + O(ε) + negl(λ)`; its communication is at most
`r(λ) poly(λ, 1/ε)` and its verifier time at most `|x| r(λ) poly(λ, 1/ε)`. The constant in
`O(ε)` is absolute; the polynomial depends only on the polynomial bounds of `Π`. -/
theorem lemma_5_7 : ∃ Cε : ℝ, CollapsingHashExists → ∀ p : Polynomial ℕ, ∃ Cq kq : ℕ,
    ∀ (C : ℕ → Str → SHIClient) (r : ℕ → ℕ), SHIClient.IsDef51 C p →
      SHIClient.NoPrivateInput C → ClassicalWithin C p →
      (∀ lam x, (C lam x).rounds = r lam) → (∀ lam, r lam ≤ p.eval lam) →
      ∀ e : Polynomial ℕ, (∀ lam, 1 ≤ e.eval lam) →
        let K : ℕ → Str → Client := fun lam x => (C lam x).toClient
        ∃ Kc : ℕ → Str → Client,
          -- negligible honest-completeness loss
          (∀ (m : Str → ℕ) (H : HonestProver K m), H.IsEfficient →
            ∃ Hc : HonestProver Kc m, Hc.IsEfficient ∧ Hc.copies = H.copies ∧
              ∀ q : Polynomial ℕ, ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam x, x.length ≤ q.eval lam →
                ∀ ρ : Matrix (Basis (m x)) (Basis (m x)) ℂ, IsDensity ρ →
                  (K lam x).acceptProb (H.server lam x ρ) - μ lam ≤
                    (Kc lam x).acceptProb (Hc.server lam x ρ)) ∧
          -- soundness reduction
          (∀ xs : ℕ → Str, (∃ q : Polynomial ℕ, ∀ lam, (xs lam).length ≤ q.eval lam) →
            ∀ Pc : (lam : ℕ) → QServer (Kc lam (xs lam)).nM (Kc lam (xs lam)).rounds,
              IsQPTServer Pc →
              ∃ P : (lam : ℕ) → QServer (K lam (xs lam)).nM (K lam (xs lam)).rounds,
                IsQPTServer P ∧ ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
                  (Kc lam (xs lam)).acceptProb (Pc lam) ≤
                    (K lam (xs lam)).acceptProb (P lam) + Cε / ((e.eval lam : ℕ) : ℝ) + μ lam) ∧
          -- communication
          (∀ q : Polynomial ℕ, ∃ lam₀, ∀ lam ≥ lam₀, ∀ x, x.length ≤ q.eval lam →
            (Kc lam x).comm ≤ r lam * (Cq * (lam + e.eval lam + 2) ^ kq)) ∧
          -- verifier time
          ImplementedWithinFn Kc (fun lam => r lam * (Cq * (lam + e.eval lam + 2) ^ kq)) := by sorry

end QMACollapse
