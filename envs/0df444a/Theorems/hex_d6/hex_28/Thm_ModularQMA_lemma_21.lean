-- Prove2me | Theorems.hex_d6.hex_28.Thm_ModularQMA_lemma_21
-- name    : ModularQMA.lemma_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:06.244144+00:00
-- url     : https://prove2.me/theorems/d628c863-e7de-5bab-8e93-a811fd0a2cdc
-- title:
--   Lemma 21 (β-security of the random-input committed SFS of §5.2, β = O(√δ)) (corrected: AoKs complete)
-- statement:
--   For every instantiation of the protocol of §5.2 with a succinct collision-resistant commitment and a state-preserving AoK scheme, and every polynomial-size family of functions $f$: for every constant $C_1$ there is $C_2$ such that for every $\delta=1/\mathrm{poly}(\lambda)$, QPT environment $E$ and QPT prover $A$ passing the computational and the Hadamard test with probability $\ge1-C_1\delta$, there is a QPT simulator such that every QPT distinguisher has advantage $\le C_2\sqrt\delta+\mathrm{negl}(\lambda)$ between the real execution of the measurement round and the ideal random-input functionality of Definition 19.
--
--   Differences from the source:
--   - generalization: the protocol of §5.2 built from a succinct collision-resistant commitment and a state-preserving AoK ("assume the existence of") → every instantiation with any succinct collision-resistant commitment and any AoK scheme satisfying Definition 11; reason: the paper's protocol is one instantiation
--   - correction: Definition 11 (state-preserving AoK) with succinctness and extraction only → Definition 11 also requires completeness: the honest prover with a valid witness is accepted with probability 1 − negl(λ); reason: an argument of knowledge is complete; as printed, a verifier that always rejects satisfies Definition 11 (counterexample), and the compiler (p. 34) needs honest AoK runs to accept
--   - reading: the protocol in Section 5.2 is β-secure against A (β = O(√δ)) → in the security game of Definition 19 for an iteration ending in the measurement round, the advantage is ≤ C₂√δ + negl(λ); reason: p. 21: the analysis is of one iteration; Lemma 21 suffices with the choice of p (p. 21)
--   - reading: A passes all tests with probability 1 − O(δ) → for every C₁ there is C₂: the test pass probabilities in the same game (key and environment averaged) are ≥ 1 − C₁δ for all λ; reason: O(·) constants are independent of δ, the prover and λ
--   - reading: the computational and Hadamard tests of the iterative protocol of §5.2 → one iteration: claw state, reply (c, d) (abort if d = 0^λ), the verifier announces the round, then the test with the two AoKs (relations: opening of c̃; Com(u,v,w) = c̃, Com(y) = c and the test condition); reason: the tests are performed in a single iteration after the first round
--   - encoding: ε = 1/poly(λ) given to the parties → ε(λ) = 1/q(λ) for a polynomial q ≥ 1; the parties receive k = q(λ) (in unary for machines); reason: same parameter regime
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Lemma 21, p. 21

import Mathlib
import Definitions.hex_3e.hex_8b.Def_ModularQMA_SFS

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Lemma 21** (p. 21, β-security). Let the protocol of §5.2 be instantiated with a succinct
collision-resistant commitment and a state-preserving succinct AoK scheme. For every constant
`C₁` there is a constant `C₂` such that, for every `δ = 1/poly(λ)`, every QPT environment `E`
and every QPT prover `A` that passes the computational and the Hadamard test with probability at
least `1 − C₁δ`, there is a QPT simulator such that every QPT distinguisher has advantage at most
`C₂√δ + negl(λ)` in the security game of Definition 19 for the measurement round (`β = O(√δ)`). -/
theorem lemma_21 : ∀ Com : Commitment, Com.IsSuccinctCR → ∀ Sch : AoKScheme,
    Sch.IsStatePreservingAoK → ∀ Fs : ℕ → SFSFun, PolyBound (fun lam => (Fs lam).size) →
    ∀ C₁ : ℝ, ∃ C₂ : ℝ, ∀ q : Polynomial ℕ, PosPoly q →
      ∀ A : ℕ → Server, IsQPTServer A → ∀ Env : (lam : ℕ) → EnvAlg (A lam).nP, IsQPTEnv Env →
        (∀ lam, 1 - C₁ * invPoly q lam ≤ envPass Com Sch (Fs lam) lam .comp (A lam) (Env lam) ∧
          1 - C₁ * invPoly q lam ≤ envPass Com Sch (Fs lam) lam .had (A lam) (Env lam)) →
        ∃ Sim : (lam : ℕ) → Sim2 (A lam).nP (Fs lam).m, IsQPTSim2 Sim ∧
          ∀ D : (lam : ℕ) → QCDist ((A lam).nP + (Env lam).nE), IsQPTQCDist D →
            ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
              |sfsReal Com.toFn lam (Fs lam)
                  (fun key c _ => sfsIter Com Sch (Fs lam) lam key (ofBits lam c) .meas)
                  (A lam) (Env lam) (D lam) -
                sfsIdeal Com.toFn lam (Fs lam) false (Sim lam) (Env lam) (D lam)| ≤
                C₂ * Real.sqrt (invPoly q lam) + μ lam := by sorry

end ModularQMA
