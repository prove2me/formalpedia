-- Prove2me | Theorems.hex_6a.hex_4c.Thm_QMACollapse_lemma_5_6
-- name    : QMACollapse.lemma_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:05.352549+00:00
-- url     : https://prove2.me/theorems/6a4cfa89-ae0f-5f44-a1e8-4b3e350c4ecf
-- title:
--   Lemma 5.6: blind delegation with round complexity poly(λ, δ) gives an argument for QMA with constant soundness s < 1 and poly(λ) rounds, preserving Definition 5.1
-- statement:
--   Assuming a blind delegation protocol with round complexity $\mathrm{poly}(\lambda,\delta)$, $\delta$ the T-depth of the computed circuit, there is an argument for QMA with completeness $1-\mathrm{negl}(\lambda)$, soundness at most a constant $s<1$, and a fixed $\mathrm{poly}(\lambda)$ number of rounds ($s$ and the polynomial independent of the QMA problem). Moreover, if the blind delegation protocol satisfies Definition 5.1, then so does the resulting interactive argument.
--
--   Differences from the source:
--   - reading: a blind delegation protocol with round complexity poly(λ, δ) → an efficient blind delegation scheme (client generated in polynomial time from (1^λ, Q)) that is a blind delegation protocol for every polynomial-size circuit family, with rounds ≤ C(λ + δ + 2)^k; reason: a protocol takes the public circuit as input (Definition 5.4)
--   - reading: an argument for QMA → an efficient (polynomial-time generated) client family with completeness 1 − negl (honest prover with witness copies) and soundness ≤ s + negl against QPT provers, rounds ≤ p(λ); s and p chosen before L; reason: Definition 2.1 without the succinctness clause, which the lemma does not claim
--   - reading: Moreover, the resulting interactive argument satisfies Definition 5.1 → second clause: from a scheme that also satisfies Definition 5.1, there is an argument with the same properties that satisfies Definition 5.1; reason: a statement cannot name 'the resulting' protocol; the second clause asserts the same construction's properties under the stronger hypothesis
--   - reading: completeness 1 − negl(λ) for an honest QPT prover with a valid witness → an honest prover of size poly(λ + |x|) given polynomially many copies of any witness ρ accepted by V_q(x) with probability ≥ 2/3 is accepted with probability ≥ 1 − μ(λ), one μ for all instances of length ≤ q(λ), for every polynomial q; reason: the proof (p. 24) gives the honest prover fresh witness copies; instance sizes are polynomially bounded in λ (§2)
--   - reading: soundness error against QPT provers on input an arbitrary state → for every sequence of no-instances of polynomially bounded length and every non-uniform QPT prover with arbitrary initial state, acceptance ≤ s + μ(λ), μ depending on the prover; reason: negligible terms may depend on the adversary (§2)
--   - encoding: QPT parties, measurements, classical computation and messages → circuits over {H, CNOT, T} in the Watrous interaction model with deferred measurement; classical messages are messages the receiver decoheres; communication = 2 · rounds · message-register size; reason: standard equivalent model of quantum interactive protocols; polynomial overhead only
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Lemma 5.6, p. 22

import Mathlib
import Definitions.hex_d7.hex_d2.Def_QMACollapse_Crypto
import Definitions.hex_27.hex_4b.Def_QMACollapse_BlindDelegation

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Lemma 5.6** (p. 22; [BLM26, Theorem 54]). Assuming a blind delegation protocol with round
complexity `poly(λ, δ)` (`δ` the T-depth of the computed circuit), there is an argument for QMA with
completeness `1 − negl(λ)`, soundness at most a constant `s < 1`, and a fixed `poly(λ)` number of
rounds (`s` and the polynomial independent of the QMA problem). Moreover, if the blind delegation
protocol satisfies Definition 5.1, then so does the resulting interactive argument. -/
theorem lemma_5_6 :
    ((∃ (S : BDScheme) (C k : ℕ), S.IsEfficient ∧ S.RoundsWithin C k ∧
        ∀ Q : ℕ → QCirc, IsPolySizeCirc Q → S.IsBlindDelegationFor Q) →
      ∃ s : ℝ, s < 1 ∧ ∃ p : Polynomial ℕ, ∀ (L : PromiseProblem) (Vq : Str → Verifier gatesHP),
        IsQMAVerifierFor L Vq → ∃ K : ℕ → Str → Client, EfficientClient K ∧
          CompleteNegl K L Vq ∧ SoundWithin K L (fun _ => s) ∧
          ∀ lam x, (K lam x).rounds ≤ p.eval lam) ∧
    ((∃ (S : BDScheme) (C k : ℕ), S.IsEfficient ∧ IsSHI S.K ∧ S.RoundsWithin C k ∧
        ∀ Q : ℕ → QCirc, IsPolySizeCirc Q → S.IsBlindDelegationFor Q) →
      ∃ s : ℝ, s < 1 ∧ ∃ p : Polynomial ℕ, ∀ (L : PromiseProblem) (Vq : Str → Verifier gatesHP),
        IsQMAVerifierFor L Vq → ∃ K : ℕ → Str → Client, EfficientClient K ∧
          CompleteNegl K L Vq ∧ SoundWithin K L (fun _ => s) ∧
          (∀ lam x, (K lam x).rounds ≤ p.eval lam) ∧ IsSHI K) := by sorry

end QMACollapse
