-- Prove2me | Theorems.hex_b7.hex_38.Thm_ModularQMA_lemma_47
-- name    : ModularQMA.lemma_47
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:49.314273+00:00
-- url     : https://prove2.me/theorems/b738c2fa-57a5-5e5a-98af-55d181e856a2
-- title:
--   Lemma 47: blindness makes Alice's post-measurement states computationally indistinguishable
-- statement:
--   For every blind classical delegation scheme satisfying Definition 38, every polynomial-size public circuit for Alice, every QPT prover and every two strings $x_1,x_2$ of polynomial length (in particular any two Alice questions), the post-measurement states $\psi^{x_1}$ and $\psi^{x_2}$ of the prover after the blindly delegated Alice measurement are computationally indistinguishable.
--
--   Differences from the source:
--   - generalization: a prover in Protocol 7, i.e. Protocol 1 compiled with the [BK25] blind delegation from OSP and honest Alice's circuit → a QPT prover in the KLVY compilation of the test with any blind classical delegation scheme satisfying Definition 38 and any polynomial-size public circuit for Alice; reason: the proofs (via Lemma 47) use only the security of Definition 38; Protocol 7 is the special case
--   - generalization: any two Alice questions x₁, x₂ ∈ Q_A → any two strings of polynomial length; reason: Definition 38 security holds for all client inputs
--   - reading: Definition 38 security "for any circuit Q, QPT adversary and two strings x₀, x₁" → for every polynomial-size circuit family Q_λ and string sequences x₀(λ), x₁(λ) of polynomial length; correctness uniformly over x and the reference system; reason: asymptotic reading of a circuit family; fixed Q, x₀, x₁ are constant sequences
--   - reading: ψ^x (§6.4) → the prover's register after the client's delegation run on input x and the extra message of Remark 39, summed over the client's outcomes; reason: Alice's answer is obtained blindly
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Lemma 47, p. 48

import Mathlib
import Definitions.hex_cb.hex_1b.Def_ModularQMA_KLVY

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Lemma 47** (p. 48). For a blind classical delegation scheme (Definition 38), every
polynomial-size public circuit for Alice and every QPT prover, the post-measurement states
`ψ^{x₁}` and `ψ^{x₂}` after Alice's (blindly delegated) measurement for any two Alice questions
`x₁, x₂` are computationally indistinguishable. -/
theorem lemma_47 : ∀ Pi : BDScheme, Pi.IsBlindDelegation →
    ∀ Q : ℕ → QCirc, PolyBound (fun lam => (Q lam).size) →
    ∀ S : ℕ → Server, IsQPTServer S → ∀ x1 x2 : ℕ → Str,
      PolyBound (fun lam => (x1 lam).length + (x2 lam).length) →
      CompIndist (k := fun lam => (S lam).nP) (fun lam => psiX Pi lam (Q lam) (x1 lam) (S lam))
        (fun lam => psiX Pi lam (Q lam) (x2 lam) (S lam)) := by sorry

end ModularQMA
